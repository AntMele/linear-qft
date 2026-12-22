import UnitaryQFT.Printer.SampleChoice
import UnitaryQFT.Printer.Blocks

/-! The final sample flag selects one of the four phases or rejects the sample. -/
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

theorem Codes.report (S : Frame) : Codes S (fun _ => Slot.reportCode) := by
  have E := Codes.fixed (Fast.fixed S false) (fun _ => Slot.Flags)
  unfold Slot.reportCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.select (orderFlags S) (.const S 3) _ _ ((E.both E).both E)
  · unfold Codes Code.read
    exact Plans.fromRead (orderBool _) (.const S 1)
      ⟨fun _ _ _ => (((Fast.trivial _).inl _).inl _).inr _⟩
  · apply Codes.both
    · apply Codes.both
      · apply Codes.inv
        apply Codes.meet
        · unfold Codes Code.read
          exact Plans.fromRead (orderBool _) (.const S 1)
            ⟨fun _ _ _ => (((Fast.trivial _).inr _).inl _).inr _⟩
        · unfold Codes Code.read
          exact Plans.fromRead (orderBool _) (.const S 1)
            ⟨fun _ _ _ => (((Fast.trivial _).inl _).inr _).inr _⟩
      · unfold Codes Code.read
        exact Plans.fromRead (orderBool _) (.const S 1)
          ⟨fun _ _ _ => (((Fast.constant _ (1 : Fin 2)).inr _).inr _).inr _⟩
    · unfold Codes Code.read
      exact Plans.fromRead (orderBool _) (.const S 1)
        ⟨fun _ _ _ => (((Fast.constant _ (0 : Fin 2)).inr _).inr _).inr _⟩

theorem Codes.verified (fm : FastNat S m) (fk : FastNat S K)
    (fp : FastNat S p) (tp : Tiny S p) (h : ∀ i, Sampling.Budget (p i) (K i)) (hx : Codes S x) :
    Codes S (fun i => Slot.verified (m i) (h i) (x i)) := by
  have J := fk.source fp tp
  have V := Order.source fk fp
  have R := (orderTwo S).join ((orderBool _).join (orderWord (fun _ => 2)) (.const S 1))
    (.const S 2)
  unfold Slot.verified
  apply Codes.thenDo (Codes.choice fm fk fp tp) _ ((orderTwo S).join V (.const S 2))
    ((FastNat.const S 2).add J)
  apply Codes.thenDo _ (Codes.report S) R (.const S 5)
  apply Codes.both
  · unfold Codes Code.read
    exact Plans.fromRead (orderTwo S) (.const S 2) ⟨fun _ _ x => (x.inl _).inr _⟩
  · apply Codes.pre (Codes.result fk fp tp (fun i => (h i).limit) hx) _ V J
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
