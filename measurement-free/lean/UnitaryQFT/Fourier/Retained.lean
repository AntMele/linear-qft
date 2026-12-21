import UnitaryQFT.Fourier.Comparisons

/-!
# Unitarity of the retained transform

For two distinct inputs, take the last differing pair. In this pair
the last differing word sees the same control on both inputs, hence
the corresponding columns are orthogonal.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped ComplexConjugate

variable {q k : ℕ}

private theorem gram_entry {U : Sq (Word q)} (h : Uᴴ * U = 1) (u v : Word q) :
    (∑ z, conj (U z u) * U z v) = if u = v then (1:ℂ) else 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply] using congrArg (fun M => M u v) h

private def wordInner (u v : Pairs q k) (i : Fin (k+1)) :=
  (∑ z, conj (wordCoupling q (high (u i).2) z (u i).1) *
      wordCoupling q (high (v i).2) z (v i).1) *
  (∑ z, conj (evenGate u i z (u i).2) * evenGate v i z (v i).2)

private theorem ordered_gram_entry (u v : Pairs q k) :
    ((ordered q k)ᴴ * ordered q k) u v = ∏ i, wordInner u v i := by
  let a (i : Fin (k+1)) (z : Word q) :=
    conj (wordCoupling q (high (u i).2) z (u i).1) *
      wordCoupling q (high (v i).2) z (v i).1
  let b (i : Fin (k+1)) (z : Word q) :=
    conj (evenGate u i z (u i).2) * evenGate v i z (v i).2
  refine Eq.trans ?_ (sum_pairs a b)
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun w _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def, ordered, Matrix.of_apply,
    map_prod, map_mul, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

theorem ordered_iso (q k : ℕ) : IsIso (ordered q k) := by
  apply isIso_gram
  ext u v
  rw [ordered_gram_entry, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp [wordInner, evenGate_control, gram_entry (wordCoupling_gram _ _)]
  rw [if_neg h]
  let s := univ.filter (fun i => u i ≠ v i)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.max' hs
  have hi : u i ≠ v i := (mem_filter.mp (s.max'_mem hs)).2
  have he : evenGate u i = evenGate v i := by
    unfold evenGate
    split
    next hj =>
      let j : Fin (k+1) := ⟨i.val+1,hj⟩
      have hj' : u j = v j := by
        by_contra hn
        have hji : j ≤ i := le_max' s j (mem_filter.mpr ⟨mem_univ _,hn⟩)
        exact Nat.not_succ_le_self i.val hji
      rw [hj']
    · rfl
  refine prod_eq_zero (mem_univ i) ?_
  unfold wordInner
  rw [he, evenGate_control, gram_entry (wordCoupling_gram _ _)]
  split
  next h₂ =>
    have h₁ : (u i).1 ≠ (v i).1 := fun e => hi (Prod.ext e h₂)
    rw [h₂, gram_entry (wordCoupling_gram _ _), if_neg h₁, zero_mul]
  · rw [mul_zero]

theorem retained_iso (q k : ℕ) : IsIso (retainedMatrix (near q (2*(k+1)))) := by
  rw [← ordered_retained, alternating_eq]
  exact ((isIso_gram _ (finalWords_gram q k)).mul (ordered_iso q k)).coords _ _

/-- A perturbation of a zero block changes its normalized overlap
with an isometry by at most the operator-norm error. -/
theorem trace_stability {p : ℕ} {V A B : Sq (Word p)} {δ : ℝ} (hv : IsIso V)
    (he : Near A B δ) :
    ‖(Vᴴ * A).trace / (2:ℂ)^p - (Vᴴ * B).trace / (2:ℂ)^p‖ ≤ δ := by
  have hc (i : Word p) : ‖(Vᴴ * (A-B)) i i‖ ≤ δ := by
    have hu := cauchy (V *ᵥ basis i) ((A-B) *ᵥ basis i)
    have h := hu.trans (mul_le_mul_of_nonneg_left (he (basis i)) (len_nonneg _))
    rw [hv, len_basis, one_mul, mul_one, mul_basis, mul_basis] at h
    simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  rw [← sub_div, ← Matrix.trace_sub, ← Matrix.mul_sub, norm_div, norm_pow, Complex.norm_ofNat,
    div_le_iff₀ (by positivity), Matrix.trace]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hc i)).trans ?_)
  simp [mul_comm]

theorem comparison_stability (even : q/2 + q/2 = q) {A : Sq (Register q k)} {δ : ℝ}
    (he : Near A (comparisonBlock q k) δ) :
    ‖((retainedMatrix (near q (2*(k+1))))ᴴ * A).trace /
      (2:ℂ)^(q*(2*(k+1))) - (1 - (loss q:ℂ))^k‖ ≤ δ := by
  rw [← (word_overlap q k even).1]
  exact trace_stability (retained_iso _ _) he

end UnitaryQFT
