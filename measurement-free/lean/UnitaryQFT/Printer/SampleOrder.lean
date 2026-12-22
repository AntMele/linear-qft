import UnitaryQFT.Printer.TableDigits
import UnitaryQFT.Slot.Build

/-! The selected indices must be sorted. A comparison with the preceding entry suffices. -/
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

theorem Fast.previous (h : Fast S i₀) : Fast S (fun i => Slot.previous (i₀ i)) :=
  .byValue (h.val.sub (.const S 1))

theorem Codes.first (fp : FastNat S p) (K : S → ℕ) :
    Codes S (fun i => Slot.first (p i) (K i)) := by
  unfold Slot.first Codes Code.read
  exact Plans.fromRead (orderWord _) fp ⟨fun _ _ x => (x.inl _).inr _⟩

theorem Codes.get (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.get (p i) (i₀ i)) := by
  unfold Slot.get Codes Code.read
  exact Plans.fromRead (orderWord _) fp ⟨fun l _ x => (((j.pull l).pair x).inr _).inr _⟩

theorem Codes.good (fm : FastNat S m) (fp : FastNat S p) (j : Fast S i₀) :
    Codes S (fun i => Slot.goodCode (m i) (p i) (i₀ i)) := by
  have E := Codes.get fp j
  unfold Slot.goodCode
  apply Codes.weaken
  exact ((Codes.first fp K).thenDo (Codes.ltConst fp j.val) (orderWord _) fp).disj
    ((E.thenDo (Codes.ltConst fp fm) (orderWord _) fp).meet
      (E.earlier (Codes.get fp j.previous) fp).inv)

theorem Codes.sorted (fm : FastNat S m) (fk : FastNat S K) (fp : FastNat S p) :
    Codes S (fun i => Slot.sortedCode (m i) (K i) (p i)) := by
  unfold Slot.sortedCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet ((Codes.first fp K).thenDo (Codes.ltConst fp fk) (orderWord _) fp)
  apply Codes.every (Indexing.fin fk) ((FastNat.const S 70000).mul fp.succ)
  exact fun l _ j => Codes.good (fm.pull l) (fp.pull l) j

end UnitaryQFT.Preprocessing.Wired.Printer
