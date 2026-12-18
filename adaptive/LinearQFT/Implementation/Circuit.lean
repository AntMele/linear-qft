import LinearQFT.Implementation.Transfer
import LinearQFT.Blocks.Width

/-!
Lemma III.1. Assemble the two injection gadgets over the entire input.
The stream is indexed starting at zero. Only its first 2L−1 states are
consumed. Neither the circuit nor the controller sees error labels.
-/

noncomputable section
namespace LinearQFT
open Resource Matrix

namespace Inject
variable {b q : ℕ}

/-- The right addend uses only the top min(b,q) bits of the suffix. -/
def leftInput (b q : ℕ) (z : Word b × Word q) :=
  scaled (2*b) (b + min b q) z.1.val

def rightInput (b q : ℕ) (z : Word b × Word q) : Word (2*b) :=
  ↑(Blocks.top b z.2).val

def adjacent (b q : ℕ) (v : Ket (Pair (2*b))) :=
  coupling (leftInput b q) (rightInput b q) v

theorem adjacent_phase (j : Word b) (y : Word q) :
    χ (leftInput b q (j,y) * rightInput b q (j,y)) = Blocks.retained b j y := by
  rw [leftInput, rightInput, χ_scaled_mul (by omega : b + min b q ≤ 2*b),
    ← Nat.cast_mul, χ_nat, Nat.cast_mul]
  rfl

theorem adjacent_exact (b q : ℕ) :
    (adjacent b q (choi (2*b))).Exact
      (diagonal (Function.uncurry (Blocks.retained b))) := by
  have he : (fun z => χ (leftInput b q z * rightInput b q z)) =
      Function.uncurry (Blocks.retained b) := funext fun ⟨j,y⟩ => adjacent_phase j y
  rw [← he]
  exact coupling_exact _ _

def stage (F : Process (Word b) (Word b))
    (C : Process (Word b × Word q) (Word b × Word q))
    (V : Process (Word q) (Word q)) : Process (Word (b+q)) (Word (b+q)) :=
  (((F.withRef (Word q)).seq C).seq (V.afterLeft (Word b))).coords
    (Blocks.packOut b q).symm (joinEquiv b q).symm

theorem stage_tp {F : Process (Word b) (Word b)}
    {C : Process (Word b × Word q) (Word b × Word q)}
    {V : Process (Word q) (Word q)} (hf : F.TP) (hc : C.TP) (hv : V.TP) :
    (stage F C V).TP :=
  (((hf.withRef _).seq hc).seq (hv.afterLeft _)).coords _ _

theorem stage_exact {F : Process (Word b) (Word b)}
    {C : Process (Word b × Word q) (Word b × Word q)}
    {V : Process (Word q) (Word q)} {U : Sq (Word q)} (hf : F.Exact (qft b))
    (hc : C.Exact (diagonal (Function.uncurry (Blocks.retained b))))
    (hv : V.Exact U) : (stage F C V).Exact (Blocks.step (qft b) (Blocks.retained b) U) :=
  (((hf.withRef _).seq hc).seq (hv.afterLeft _)).coords _ _

end Inject

namespace Blocks.Layout
open Inject
variable {b n L : ℕ}

def consume : {n L : ℕ} → Layout b n L → (ℕ → Ket (Pair (2*b))) →
    Process (Word n) (Word n)
  | _, _, .last .., v => block _ (v 0)
  | _, _, .more _ s, v =>
    stage (block b (v 0)) (adjacent b _ (v 1)) (consume s (fun i => v (i+2)))

/-- Every input stream of normalized resources gives a trace-preserving
process. This includes all the branches on which decoding failed. -/
theorem consume_tp (s : Layout b n L) (v : ℕ → Ket (Pair (2*b)))
    (hn : ∀ i < copies L, len (v i) = 1) : (s.consume v).TP := by
  induction s generalizing v with
  | last => exact block_tp _ (hn 0 (by decide))
  | @more q L hb s ih =>
    have hl := s.dimensions.1
    refine stage_tp (block_tp _ (hn 0 (by unfold copies; omega)))
      (coupling_tp _ _ (hn 1 (by unfold copies; omega))) (ih _ ?_)
    intro i hi
    exact hn _ (by unfold copies at *; omega)

/-- On every history, the scalar multiplying the block unitary is independent
of the input. The normalization is over all histories. -/
theorem consume_exact (s : Layout b n L) (v : ℕ → Ket (Pair (2*b)))
    (h : ∀ i < copies L, v i = choi (2*b)) : (s.consume v).Exact s.approx := by
  induction s generalizing v with
  | @last a _ ha =>
    rw [consume, h 0 (by decide), approx]
    exact block_exact (by omega)
  | @more q L _ s ih =>
    have hl := s.dimensions.1
    rw [consume, h 0 (by unfold copies; omega), h 1 (by unfold copies; omega), approx]
    refine stage_exact (block_exact (by omega)) (adjacent_exact _ _) (ih _ ?_)
    intro i hi
    exact h _ (by unfold copies at *; omega)

theorem ideal_diamond (s : Layout b n L) :
    (s.consume (fun _ => choi (2*b))).DiamondLE (fourierChannel n) (2 * truncError b L) := by
  simpa only [zero_add] using
    (s.consume_exact (fun _ => choi (2*b)) (fun _ _ => rfl)).diamond.triangle s.diamond

end Blocks.Layout
end LinearQFT
