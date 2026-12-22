import UnitaryQFT.Printer.TableDigits
import UnitaryQFT.Slot.Build

/-! Printing the prefix length requires only repeated additions and wire selection. -/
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

theorem Codes.unaryScale (fb : FastNat S b) (fn : FastNat S n) :
    Codes S (fun i => Unary.scale (b i) (n i)) := by
  unfold Unary.scale
  apply Codes.same
  apply Codes.sumRead fb (Indexing.fin fn)
  · exact fun _ _ _ => ⟨fun _ _ x => x.inr _⟩
  · exact fun _ _ _ _ => rfl

theorem Codes.unaryLength (fp : FastNat S p) (fb : FastNat S b) :
    Codes S (fun i => Unary.lengthCode (p i) (b i)) := by
  have I := orderWord b
  have X := Codes.number (fun i => Unary.Three (b i)) (fp.add (.const S 6)) fb
  have F (k : S → ℕ) (fk : FastNat S k) :
      Codes S (fun i => (Unary.scale (b i) (k i)).pre
        (u:=fun z : Unary.Three (b i) => z.2.1)
        (r:=fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun _ _ => rfl) (wordOrder (b i))) :=
    (Codes.unaryScale fb fk).pre ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩ I fb _
  unfold Unary.lengthCode
  apply Codes.weaken
  apply Codes.minus _ _ fb
  · apply Codes.plus (F _ ((FastNat.const S 32).mul fp)) _ fb
    unfold Codes Code.read
    exact Plans.fromRead I fb ⟨fun _ _ x => ((x.inr _).inr _).inr _⟩
  · apply Codes.plus _ (F _ (fp.add (.const S 2))) fb
    apply Codes.plus X _ fb
    apply Codes.pre (Codes.unaryScale fb ((FastNat.const S 2).mul fp)) _ I fb
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
