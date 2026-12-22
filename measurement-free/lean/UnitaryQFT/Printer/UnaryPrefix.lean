import UnitaryQFT.Printer.UnaryMask

/-! Check the requested prefix of the random word against zero. -/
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

theorem Codes.noHit (fn : FastNat S n) : Codes S (fun i => Unary.noHit (n i)) := by
  unfold Unary.noHit
  apply Codes.same
  apply Codes.noneSet (Indexing.fin fn) (.const S 51)
  intro T r l j hj
  exact (Codes.wire ((hj.pair (Fast.trivial T)).inl _)).meet (Codes.wire (hj.inr _))

theorem Codes.prefixZero (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => Unary.zerosCode (b i)) := by
  have H := fb.two tb
  unfold Unary.zerosCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.thenDo _ (Codes.noHit H) ((Order.flags H).join (orderWord _) H) (H.add H)
  apply Codes.both
  · apply Codes.pre (Codes.unaryMask fb tb) _ (orderWord _) fb
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => (x.inl _).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead (orderWord _) H ⟨fun _ _ x => (x.inr _).inr _⟩

theorem Codes.passed (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => Unary.passCode (b i)) := by
  unfold Unary.passCode
  apply Codes.weaken
  apply Codes.same
  apply Codes.meet
  · apply Codes.pre (Codes.isZero (.const S 6)).inv _ (orderWord _) (.const S 6)
    · exact fun _ _ _ => rfl
    · exact ⟨fun _ _ x => ((x.inl _).inr _).inr _⟩
  · apply Codes.pre (Codes.prefixZero fb tb) _ ((orderWord b).join (orderWord _) fb)
      (fb.add (fb.two tb))
    exact Map.elim ⟨fun _ _ x => (x.inl _).inr _⟩ ⟨fun _ _ x => ((x.inr _).inr _).inr _⟩

end UnitaryQFT.Preprocessing.Wired.Printer
