import UnitaryQFT.Printer.SamplePositions
import UnitaryQFT.Printer.SampleLayout

/-! The bounds on the selected count and positions are checked on all inputs. -/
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

namespace Codes

theorem cnt (K : S → ℕ) (fp : FastNat S p) :
    Codes S (fun i => Slot.cnt (K i) (p i)) := by
  unfold Slot.cnt Codes Code.read
  exact Plans.fromRead (orderWord _) fp.slotWidth ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩

theorem pos (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.pos (K i) (p i)) := by
  unfold Slot.pos
  apply Codes.pre (locations fk fp) _ (Order.slice K fp) (fk.slice fp)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => (x.inr _).inr _⟩

theorem sampleValid (fk : FastNat S K) (fp : FastNat S p)
    (tp : Tiny S p) (h : ∀ i, K i ≤ 2^p i) :
    Codes S (fun i => Slot.validCode (h i)) := by
  have E := fp.slotWidth
  unfold Slot.validCode
  apply Codes.same
  exact ((cnt K fp).thenDo (leConst E fk) (orderWord _) E).meet
    ((pos fk fp).thenDo (leConst E (fp.two tp)) (orderWord _) E)

theorem sampleCounts (fk : FastNat S K) (fp : FastNat S p) (h : ∀ i, K i ≤ 2^p i) :
    Codes S (fun i => Slot.countCode (h i)) := by
  have B := (FastNat.const S 7).add fp
  have E := fp.slotWidth
  have V := liftWidth E B
  unfold Slot.countCode
  apply Codes.same
  apply Codes.both _ (((cnt K fp).thenDo V (orderWord _) E).both
    ((pos fk fp).thenDo V (orderWord _) E))
  apply Codes.plus _ (number (fun i => Slot.Query (K i) (p i)) (.const S 1) B) B
  apply Codes.pre (liftWidth fp B) _ (orderWord _) fp
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => ((x.inl _).inl _).inr _⟩

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
