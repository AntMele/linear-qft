import UnitaryQFT.Printer.RawOrder

/-! The comparison adds a constant with a single set bit. To print any of its wires we compare the wire index with the exponent, even when the constant itself is long. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Encoding.Sparse

namespace Codes

theorem singlePower (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (fn : FastNat S n) (fm : FastNat S m) :
    Codes S (fun i => Code.constant (A i) (n i) (2^m i)) := by
  unfold Code.constant Codes
  apply Plans.fromRead (orderWord _) fn
  constructor
  intro T r l j hj
  simp only [Nat.testBit_two_pow]
  exact ((fm.pull l).eq hj.val).bool.inl _

theorem highMask (fm : FastNat S m) : Codes S (fun i => Code.hi (m i)) := by
  unfold Code.hi Codes
  apply Plans.fromRead (orderWord _) (fm.add (.const S 3))
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).val < m (r i)) (hj.val.lt (fm.pull l))
  · intro U q z h
    simp only [dif_pos (h _)]
    apply Fast.inr
    apply Fast.pair _ (Fast.trivial _)
    apply Fast.byValue
    simp only [Fin.val_rev]
    exact ((fm.pull l).sub hj.val.succ).pull z
  · intro U q z h
    simp only [dif_neg (h _)]
    exact (Fast.fixed U false).inl _

theorem unary (fm : FastNat S m) (fs : FastNat S s) :
    Codes S (fun i => Code.unary (m i) (s i)) := by
  unfold Code.unary
  apply Codes.weaken
  apply vector (Indexing.fin fm) (((FastNat.const S 34000).mul fs.succ).add (.const S 20))
  intro T r l j hj
  apply Codes.same
  exact (leConst (fs.pull l) hj.val).inv

theorem topBit {j : ∀ i, Fin (s i)} (h : Fast S j) :
    Codes S (fun i => Code.top (s i) (j i)) := by
  unfold Code.top Codes
  apply Plans.fromRead (orderBool _) (.const S 1)
  exact Map.const _ (h.inr _)

theorem above (fm : FastNat S m) (fs : FastNat S s) :
    Codes S (fun i => Code.above (m i) (s i)) := by
  have P := fm.add (.const S 3)
  have H := (unary fm fs).thenDo (highMask fm) (orderLine fm) fm
  have X := liftWidth fm P
  have L := H.pre (x:=fun i => leftRead (A:=Word (s i)) (B:=Word (m i)))
    ⟨fun _ _ h => (h.inl _).inr _⟩ (orderWord s) fs
    (fun i => reads_left (Word (s i)) (Word (m i)))
  have R := X.pre (x:=fun i => rightRead (A:=Word (s i)) (B:=Word (m i)))
    ⟨fun _ _ h => (h.inr _).inr _⟩ (orderWord m) fm
    (fun i => reads_right (Word (s i)) (Word (m i)))
  have B := singlePower (fun i => Word (s i) × Word (m i)) P fm
  unfold Code.above
  apply Codes.weaken
  apply Codes.same
  apply ((R.plus B P).plus ((L.plus L P).plus L P) P).thenDo _ (orderWord _) P
  apply topBit
  exact Fast.byValue (fm.add (.const S 2))

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
