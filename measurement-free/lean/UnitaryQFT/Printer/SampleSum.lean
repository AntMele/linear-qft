import UnitaryQFT.Printer.UnaryLength
import UnitaryQFT.Printer.UnaryPrefix

/-! The same tally circuit computes degrees, positions and quarter turns. -/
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

theorem FastNat.slotWidth (fp : FastNat S p) : FastNat S (fun i => Slot.width (p i)) :=
  (FastNat.const S 9).add ((FastNat.const S 2).mul fp)

theorem FastNat.tally (fm : FastNat S m) (fn : FastNat S n) (fb : FastNat S b) :
    FastNat S (fun i => Slot.cost (m i) (n i) (b i)) :=
  ((fm.mul fb).add (fm.mul (((FastNat.const S 9).mul fn).add
    ((FastNat.const S 7).mul fb)))).add
    ((fm.mul ((FastNat.const S 133).mul fb).succ).add ((FastNat.const S 7).mul fb))

namespace Codes
variable {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem addAll (fm : FastNat S m) (fb : FastNat S b) :
    Codes S (fun i => Slot.addAll (m i) (b i)) := by
  unfold Slot.addAll
  apply Codes.sumRead fb (Indexing.fin fm)
  · exact fun _ _ j => ⟨fun l _ x => ((j.pull l).pair x).inr _⟩
  · exact fun _ _ _ _ => rfl

theorem tally {v : ∀ i, Fin (m i) → A i → Word (b i)}
    {z : ∀ i j, Code (v i j) (n i)}
    (fm : FastNat S m) (fn : FastNat S n) (fb : FastNat S b)
    (w : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : ∀ i, Fin (m (r i))}, Fast T j →
      Codes T (fun i => z (r i) (j i))) :
    Codes S (fun i => Slot.tally (z i)) :=
  (Codes.gather (Indexing.fin fm) (orderWord _) fb fn w).thenDo
    (addAll fm fb) (Order.words m fb) (fm.mul fb)

theorem chooseWord {v : ∀ i, A i → Bool} {z : ∀ i, A i → Word (p i)}
    {x : ∀ i, Code (v i) (n i)} {y : ∀ i, Code (z i) (m i)}
    (hx : Codes S x) (hy : Codes S y) (fp : FastNat S p) (fb : FastNat S b) (fd : FastNat S d) :
    Codes S (fun i => Slot.chooseWord (x i) (y i) (b i) (d i)) := by
  unfold Slot.chooseWord
  apply Codes.weaken
  apply Codes.same
  exact Codes.select (orderWord _) fb hx
    ((hy.thenDo (Codes.liftWidth fp fb) (orderWord _) fp).plus (Codes.number A fd fb) fb)
    (Codes.number A (.const S 0) fb)

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
