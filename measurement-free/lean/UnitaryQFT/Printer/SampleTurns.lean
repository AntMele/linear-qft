import UnitaryQFT.Printer.SamplePositions

/-! Two tag bits specify the contribution of an active request to the phase. -/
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

theorem Codes.quarterBits (p : S → ℕ) (j : Fast S i₀) :
    Codes S (fun i => Slot.toQuarter (p i) (i₀ i)) := by
  unfold Slot.toQuarter Codes Code.read
  apply Plans.fromRead (orderWord _) (.const S 2)
  constructor
  intro T r l x hx
  apply Fast.branch (P:=fun i => (x i).val = 0) (hx.val.eq (.const T 0))
  · intro U s w he
    simp only [he,if_true]
    exact (((j.pull (l.comp w)).pair (((Fast.trivial U).inl _).inl _)).inr _).inr _
  · intro U s w he
    simp only [he,if_false]
    exact (((j.pull (l.comp w)).pair (((Fast.trivial U).inr _).inl _)).inr _).inr _

theorem Codes.quarter (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.quarter (K i) (p i)) := by
  unfold Slot.quarter
  apply Codes.same
  apply Codes.tally fk (fp.onCost.add (.const S 4109)) (.const S 2)
  intro T r l j hj
  unfold Slot.turnCode
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) (.const T 2) (Codes.active (fp.pull l) hj)
    (Codes.quarterBits _ hj) (Codes.number _ (.const T 0) (.const T 2))

end UnitaryQFT.Preprocessing.Wired.Printer
