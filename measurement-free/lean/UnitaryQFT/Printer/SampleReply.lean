import UnitaryQFT.Printer.SampleQueries
import UnitaryQFT.Printer.SampleTurns

/-! Combining all replies with the length and range checks. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}
open Unary Sampling Reciprocal Slot
variable {K P : S → ℕ} {i₀ : ∀ i, Fin (K i)}
  {f : ∀ i, Slot.Reader (K i) (p i)} {x : ∀ i, Code (f i) (g i)}

theorem FastNat.reserve (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Sampling.reserve (p i)) :=
  ((FastNat.const S 7).add fp).two ((Tiny.const S 7).add tp)

theorem Order.coin (S : Frame) (p : S → ℕ) :
    Order S (fun i => coinOrder (p i)) :=
  (orderWord _).join (orderWord _) (.const S 6)

namespace Codes

theorem allUsed (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.allCode (K i) (p i)) := by
  have E := fp.slotWidth
  have C := ((((FastNat.const S 7).mul E).add ((FastNat.const S 34000).mul E.succ)).add
    (.const S 6)).add (.const S 99)
  unfold Slot.allCode
  apply Codes.same
  apply Codes.every (Indexing.fin fk) C
  intro T r l j hj
  unfold Slot.one
  apply Codes.disj _ (Codes.wire ((hj.pair (Fast.trivial T)).inr _))
  apply Codes.pre (leConst (E.pull l) hj.val) _ (orderWord _) (E.pull l)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => (x.inl _).inr _⟩

theorem hitCode (fk : FastNat S K) (fp : FastNat S p) (hx : Codes S x) :
    Codes S (fun i => Slot.hitCode (x i)) := by
  have E := (ask fk fp).thenDo hx (Order.requests K fp) (fk.mul fp.digitWidth)
  exact ((cnt K fp).both E).thenDo (allUsed fk fp)
    ((orderWord _).join (Order.flags fk) fp.slotWidth) (fp.slotWidth.add fk)

theorem probe (fk : FastNat S K) (fp : FastNat S p) (tp : Tiny S p)
    (h : ∀ i, K i ≤ 2^p i) : Codes S (fun i => Slot.probeCode (h i)) := by
  have B := (FastNat.const S 7).add fp
  have E := orderWord (fun i => 7+p i)
  have C := (FastNat.const S 6).add (fp.reserve tp)
  have V := (sampleCounts fk fp h).thenDo (unaryLength fp B)
    (E.join (E.join E B) B) (B.add (B.add B))
  unfold Slot.probeCode
  apply Codes.thenDo _ (passed B ((Tiny.const S 7).add tp)) (E.join (Order.coin S p) B) (B.add C)
  apply Codes.both
  · apply Codes.pre V _ (Order.query fk fp) (fk.query fp)
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead (Order.coin S p) C ⟨fun _ _ x => (x.inr _).inr _⟩

theorem result (fk : FastNat S K) (fp : FastNat S p) (tp : Tiny S p)
    (h : ∀ i, K i ≤ 2^p i) (hx : Codes S x) :
    Codes S (fun i => Slot.resultCode (h i) (x i)) := by
  unfold Slot.resultCode
  apply Codes.both
  · apply Codes.meet _ (probe fk fp tp h)
    apply Codes.pre ((sampleValid fk fp tp h).meet (hitCode fk fp hx)) _
      (Order.query fk fp) (fk.query fp)
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · apply Codes.pre (quarter fk fp) _ (Order.slice K fp) (fk.slice fp)
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => ((x.inr _).inl _).inr _⟩

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
