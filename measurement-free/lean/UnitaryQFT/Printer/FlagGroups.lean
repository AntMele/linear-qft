import UnitaryQFT.Printer.PrintRefinement

/-! The position of a group determines all its literal wires. Checking whether a flag is valid uses the same order as reading that group. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Encoding.Sparse

theorem FastNat.countWidth (fm : FastNat S m) :
    FastNat S (fun i => Encoding.countWidth (m i)) :=
  (FastNat.const S 2).clog fm.succ

theorem orderLine (fk : FastNat S k) :
    Order S (fun i => Code.lineOrder (k i)) := (Indexing.fin fk).flags

theorem orderPanel (_fn : FastNat S n) (fk : FastNat S k) :
    Order S (fun i => Code.panelOrder (n i) (k i)) :=
  (Order.refl S (fun i => Fin (n i))).arr (orderLine fk) fk

theorem orderFlagRows (_fn : FastNat S n) (fk : FastNat S k) :
    Order S (fun i => Code.flagOrder (n i) (k i)) :=
  (Order.refl S (fun i => Fin (n i))).arr ((orderBool S).join (orderLine fk) (.const S 1)) ((FastNat.const S 1).add fk)

namespace Codes

theorem nonblank (fk : FastNat S k) : Codes S (fun i => Code.nonblank (k i)) := by
  unfold Code.nonblank
  apply Codes.weaken
  apply Codes.same
  exact (allOff (Indexing.fin fk)).inv

theorem flagGroup (fk : FastNat S k) : Codes S (fun i => Code.group (k i)) := by
  unfold Code.group
  apply Codes.weaken
  apply Codes.same
  apply vector (Indexing.fin fk) (.const S (6+6+39))
  intro T r l j hj
  apply meet
  · apply wire
    exact (Fast.trivial _).inl _
  · apply wire
    exact (hj.pair (Fast.trivial _)).inr _

theorem validGroup (fk : FastNat S k) : Codes S (fun i => Code.validGroup (k i)) := by
  unfold Code.validGroup
  apply Codes.weaken
  apply disj
  · apply inv
    apply wire
    exact (Fast.trivial _).inl _
  · apply Codes.pre (nonblank fk) _ (orderLine fk) fk
    exact ⟨fun _ _ h => (h.inr _).inr _⟩

theorem groups (fn : FastNat S n) (fk : FastNat S k) :
    Codes S (fun i => Code.groups (n i) (k i)) := by
  unfold Code.groups
  apply Codes.weaken
  have E := (FastNat.const S 1).add fk
  apply gather (Indexing.fin fn) (orderLine fk) fk
    (((FastNat.const S 7).mul E).add ((FastNat.const S 466).mul fk))
  intro T r l j hj
  apply Codes.pre (flagGroup (fk.pull l)) _
    ((orderBool T).join (orderLine (fk.pull l)) (.const T 1)) (E.pull l)
  exact ⟨fun h _ x => ((hj.pull h).pair x).inr _⟩

theorem validGroups (fn : FastNat S n) (fk : FastNat S k) :
    Codes S (fun i => Code.validGroups (n i) (k i)) := by
  unfold Code.validGroups
  apply Codes.weaken
  apply Codes.same
  have E := (FastNat.const S 1).add fk
  apply every (Indexing.fin fn) (((FastNat.const S 7).mul E).add
    ((FastNat.const S 34300).mul fk.succ))
  intro T r l j hj
  apply Codes.pre (validGroup (fk.pull l)) _
    ((orderBool T).join (orderLine (fk.pull l)) (.const T 1)) (E.pull l)
  exact ⟨fun h _ x => ((hj.pull h).pair x).inr _⟩

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
