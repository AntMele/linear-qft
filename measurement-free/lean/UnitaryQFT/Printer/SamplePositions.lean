import UnitaryQFT.Printer.SampleSum
import UnitaryQFT.Printer.SampleOrder

/-! Computing the total requested degree and the sum of the digit indices. -/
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

theorem FastNat.onCost (fp : FastNat S p) : FastNat S (fun i => Slot.onCost (p i)) :=
  (((FastNat.const S 7).mul fp.slotWidth).add ((FastNat.const S 34000).mul
    fp.slotWidth.succ)).add (.const S 20)

theorem FastNat.samplePrice (fp : FastNat S p) : FastNat S (fun i => Slot.price (p i)) :=
  (((((FastNat.const S 35000).mul fp.succ).add ((FastNat.const S 6).mul fp)).add fp).add
    ((FastNat.const S 2400).mul fp.slotWidth)).add (.const S 3)

theorem FastNat.locCost (fp : FastNat S p) : FastNat S (fun i => Slot.locCost (p i)) :=
  (((fp.onCost.add ((FastNat.const S 6).mul fp)).add fp).add
    ((FastNat.const S 2400).mul fp.slotWidth)).add (.const S 3)

namespace Codes

theorem slotHead (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.head (p i) (i₀ i)) := by
  unfold Slot.head
  apply Codes.weaken
  apply Codes.same
  exact ((first fp K).thenDo (ltConst fp j.val) (orderWord _) fp).inv

theorem active (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.active (p i) (i₀ i)) := by
  unfold Slot.active
  apply Codes.same
  apply Codes.inv
  apply Codes.pre (leConst fp.slotWidth j.val) _ (orderWord _) fp.slotWidth
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => (x.inl _).inr _⟩

theorem point (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.point (p i) (i₀ i)) := by
  unfold Slot.point Codes Code.read
  exact Plans.fromRead (orderWord _) fp
    ⟨fun l _ x => (((j.pull l).pair (x.inr _)).inr _).inr _⟩

theorem required (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.requiredCode (K i) (p i)) := by
  unfold Slot.requiredCode
  apply Codes.same
  apply Codes.tally fk fp.samplePrice fp.slotWidth
  intro T r l j hj
  unfold Slot.amountCode
  apply Codes.same
  have H := fp.pull l
  exact (slotHead H hj).chooseWord (get H hj) H H.slotWidth (.const T 1)

theorem locations (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.locations (K i) (p i)) := by
  unfold Slot.locations
  apply Codes.same
  apply Codes.tally fk fp.locCost fp.slotWidth
  intro T r l j hj
  unfold Slot.placeCode
  apply Codes.same
  have H := fp.pull l
  exact (active H hj).chooseWord (point H hj) H H.slotWidth (.const T 1)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
