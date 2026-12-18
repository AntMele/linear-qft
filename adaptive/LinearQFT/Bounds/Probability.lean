import LinearQFT.Bounds.Physical
import LinearQFT.Quantum.Statistics

/-!
Appendix D, including the probability of the histories that can actually
occur on the zero input. The projection onto the ideal output succeeds
with probability at least 1 − ε/2. Histories using strictly fewer than n/2
quantum operations therefore have total probability at most ε.
-/

noncomputable section
namespace LinearQFT
open Finset Matrix

namespace Process
variable {A B : Type} [Fintype A] [Fintype B] {F : Process A B}

theorem probability_pure (F : Process A B) (x : Ket A) (i : F.Outcome) :
    F.probability (pureState x) i = len (F.K i *ᵥ x)^2 := by
  simp only [probability,pure_evolve,trace_pure,← Complex.ofReal_pow,Complex.ofReal_re]

/-- Probability of the rank-one test for y, after discarding the history. -/
def success (F : Process A B) (x : Ket A) (y : Ket B) :=
  ∑ i, ‖star y ⬝ᵥ (F.K i *ᵥ x)‖^2

theorem success_trace (F : Process A B) (x : Ket A) (y : Ket B) :
    F.success x y = (pureState y * F.act (pureState x)).trace.re := by
  simp only [success,act,Matrix.mul_sum,trace_sum,Complex.re_sum,pure_evolve,
    trace_pure_mul,← Complex.ofReal_pow,Complex.ofReal_re]

theorem TP.success_bound [DecidableEq B] (hf : F.TP) {x : Ket A} {y : Ket B}
    (hx : len x = 1) (hy : len y = 1) {ε : ℝ}
    (he : TraceLE (F.act (pureState x) - pureState y) ε) :
    1 - ε/2 ≤ F.success x y := by
  have hh := (Complex.re_le_norm _).trans (he _ (reflection_iso hy).op)
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,reflection_self hy,act,Matrix.mul_sum,
    trace_sum,Complex.re_sum] at hh
  simp only [pure_evolve,reflection_pure,sum_sub_distrib,hf x,hx,← Finset.mul_sum] at hh
  unfold success
  linarith

theorem TP.low_overlap_mass [DecidableEq B] (hf : F.TP) {x : Ket A} {y : Ket B}
    (hx : len x = 1) (hy : len y = 1) {ε : ℝ}
    (he : TraceLE (F.act (pureState x) - pureState y) ε)
    (s : Finset F.Outcome)
    (hs : ∀ i ∈ s, 2 * ‖star y ⬝ᵥ (F.K i *ᵥ x)‖^2 ≤ len (F.K i *ᵥ x)^2) :
    ∑ i ∈ s, F.probability (pureState x) i ≤ ε := by
  let d (i : F.Outcome) := len (F.K i *ᵥ x)^2 - ‖star y ⬝ᵥ (F.K i *ᵥ x)‖^2
  have hd (i : F.Outcome) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hy] using cauchy y (F.K i *ᵥ x)) _
  calc
    _ ≤ ∑ i ∈ s, 2 * d i := by
      apply sum_le_sum
      intro i hi
      rw [probability_pure]
      unfold d
      linarith [hs i hi]
    _ ≤ ∑ i, 2 * d i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => mul_nonneg (by norm_num) (hd i))
    _ = 2 * (1 - F.success x y) := by
      simp only [← mul_sum,d,sum_sub_distrib,hf x,hx,one_pow,success]
    _ ≤ ε := by linarith [hf.success_bound hx hy he]

end Process

namespace Physical
open Assembly Locality

variable {n : ℕ} {S T : Set Wire} {F : Process (Word n) (Word n)}
    {t : F.Outcome → Tape} {ε : ℝ}

theorem cheap_mass (h : Exec S T (word data n) (word data n) F t)
    (hf : F.TP) (he : F.DiamondLE (fourierChannel n) ε) :
    (∑ i with 2*count (t i) < n, F.probability (pureState (basis 0)) i) ≤ ε := by
  have hx : TraceLE (pureState (basis (0 : Word n))) 1 := by
    simpa using TraceLE.pure (basis (0 : Word n))
  have hd := he.noRef hx
  rw [fourierChannel,Process.single_act,pure_evolve,qft_zero] at hd
  refine hf.low_overlap_mass (len_basis _) (len_plus n) hd _ ?_
  intro j hj
  obtain ⟨i,hi⟩ := untouched_position (mem_filter.mp hj).2
  exact overlap_half i (input_zero (execution h j) hi)

theorem positive_branch (h : Exec S T (word data n) (word data n) F t)
    (hf : F.TP) (he : F.DiamondLE (fourierChannel n) ε) (hε : ε < 1) :
    ∃ i, 0 < F.probability (pureState (basis 0)) i ∧ n ≤ 2*count (t i) := by
  by_contra! hbad
  have hh := cheap_mass h hf he
  have ht : ∑ i, F.probability (pureState (basis 0)) i = 1 := by
    simp only [Process.probability_pure,hf (basis 0),len_basis,one_pow]
  apply (not_le_of_gt hε)
  rw [← ht]
  refine le_trans (le_of_eq ?_) hh
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hnot
  have hz : F.probability (pureState (basis 0)) i ≤ 0 :=
    not_lt.mp fun hp => hnot (mem_filter.mpr ⟨hi,hbad i hp⟩)
  exact le_antisymm hz (by rw [Process.probability_pure]; exact sq_nonneg _)

end Physical
end LinearQFT
