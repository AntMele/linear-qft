import UnitaryQFT.Phases.Tail

/-!
# Signed weights for imperfect compensating phases (Appendix J)

The test acts on arbitrary functions of the extra shifts. Its weight on each
coordinate is either the signed average or evaluation at zero minus that
average. We bound the sum of absolute weights by 3^n.
-/

noncomputable section

namespace UnitaryQFT.Batch

open Matrix Finset LinearQFT

variable {K : Type} [Fintype K] [DecidableEq K] {k t : ℕ}

def weight (q : ℤ) (z : Word k) : ℂ :=
  χ ((- (q : Word k)) * z) / (2:ℂ)^k

def slice (S : Finset K) (q : K → ℤ) (i : K) (z : Word k) : ℂ :=
  if i ∈ S then (if z = 0 then 1 else 0) - weight (q i) z else weight (q i) z

def test (k t : ℕ) (q : K → ℤ) : Functional (K → Word k) :=
  ∑ S ∈ (univ : Finset K).powerset with S.card ≤ t,
    ∑ z : K → Word k, (∏ i, slice S q i (z i)) • LinearMap.proj z

theorem weight_mass (k : ℕ) (q : ℤ) : ∑ z : Word k, ‖weight q z‖ = 1 := by
  simp [weight]

omit [Fintype K] in
theorem slice_mass (k : ℕ) (S : Finset K) (q : K → ℤ) (i : K) :
    ∑ z : Word k, ‖slice S q i z‖ ≤ if i ∈ S then 2 else 1 := by
  by_cases h : i ∈ S
  · simp only [slice, if_pos h]
    refine le_trans (sum_le_sum (fun z _ => norm_sub_le _ _)) ?_
    rw [sum_add_distrib, weight_mass]
    simp [apply_ite norm]
    norm_num
  · simp only [slice, if_neg h, weight_mass, le_refl]

theorem test_mass (k : ℕ) (S : Finset K) (q : K → ℤ) :
    ∑ z : K → Word k, ‖∏ i, slice S q i (z i)‖ ≤ 2 ^ S.card := by
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun i (z : Word k) => ‖slice S q i z‖)]
  refine le_trans (prod_le_prod (fun _ _ => by positivity) (fun i _ => slice_mass k S q i)) ?_
  rw [← prod_filter]
  simp

theorem test_bound (t : ℕ) (q : K → ℤ) (F : (K → Word k) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ z, ‖F z‖ ≤ δ) :
    ‖test k t q F‖ ≤ 3^Fintype.card K * δ := by
  simp only [test, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine le_trans (norm_sum_le _ _) ?_
  let masks := (univ : Finset K).powerset.filter fun S => S.card ≤ t
  calc
    _ ≤ ∑ S ∈ masks, (2:ℝ)^S.card * δ := by
      refine sum_le_sum fun S _ => le_trans (norm_sum_le _ _) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (test_mass k S q) hδ)
      rw [sum_mul]
      exact sum_le_sum fun z _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _)
    _ ≤ ∑ S ∈ (univ : Finset K).powerset, (2:ℝ)^S.card * δ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← sum_mul]
      have he := prod_one_add (f := fun _ : K => (2:ℝ)) univ
      norm_num [prod_const] at he
      simpa using congrArg (· * δ) he.symm

theorem test_product (t : ℕ) (q : K → ℤ) (f : K → Word k → ℂ) :
    test k t q (fun z => ∏ i, f i (z i)) =
    ∑ S ∈ (univ : Finset K).powerset with S.card ≤ t,
      ∏ i, ∑ z, slice S q i z * f i z := by
  simp only [test, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => slice S q i z * f i z)).symm

theorem weighted_mode (k : ℕ) (q d : ℤ) :
    ∑ z : Word k, weight q z * χ ((d : Word k) * z) = meanChar k (d-q) := by
  have he (z : Word k) :
      weight q z * χ ((d : Word k) * z) = χ (((d-q : ℤ) : Word k) * z) / (2:ℂ)^k := by
    rw [weight, div_mul_eq_mul_div, ← χ_add, Int.cast_sub, sub_mul, neg_mul, neg_add_eq_sub]
  simp_rw [he, ← sum_div, meanChar]

omit [Fintype K] in
theorem slice_eval (S : Finset K) (q : K → ℤ) (i : K) (f : Word k → ℂ) :
    ∑ z, slice S q i z * f z =
      if i ∈ S then f 0 - ∑ z, weight (q i) z * f z else ∑ z, weight (q i) z * f z := by
  by_cases hi : i ∈ S
  · simp [slice, hi, sub_mul, sum_sub_distrib, ite_mul]
  · simp [slice, hi]

/-- At every unaffected coordinate the signed sum implements an exact
equality test. The affected coordinates can behave arbitrarily. -/
theorem weighted_sparse {J : Type} [Fintype J] [DecidableEq J]
    {E : Matrix K J ℤ} (h : BinaryDistance E (2*t))
    (d q : J → ℤ) (g : K → Word k → ℂ) (N : Finset K) (hn : N.card ≤ t)
    (hg : ∀ i ∉ N, ∀ z, g i z = 1) :
    test k t (E *ᵥ q) (fun z => ∏ i, χ (((E *ᵥ d) i : Word k) * z i) * g i (z i)) =
      (if supp k (d - q) = ∅ then 1 else 0) * ∏ i, g i 0 := by
  let f (i : K) (z : Word k) := χ (((E *ᵥ d) i : Word k) * z) * g i z
  let b (i : K) := ∑ z, weight ((E *ᵥ q) i) z * f i z
  let D := supp k (E *ᵥ (d - q))
  have hb (i : K) (hi : i ∉ N) : b i = if i ∈ D then 0 else 1 := by
    simp only [b, f, hg i hi, mul_one, weighted_mode, meanChar_eq, D, mem_supp,
      mulVec_sub, Pi.sub_apply, ite_not]
  have h₀ (i : K) : f i 0 = g i 0 := by simp [f]
  rw [test_product t (E *ᵥ q) f]
  simp_rw [slice_eval, h₀]
  let w (S : Finset K) := ∏ i, if i ∈ S then g i 0 - b i else b i
  change (∑ S ∈ (univ : Finset K).powerset with S.card ≤ t, w S) = _
  split_ifs with he
  · have hz : D = ∅ := encode_zero E he
    rw [one_mul]
    have hall : ∑ S ∈ (univ : Finset K).powerset, w S = ∏ i, g i 0 := by
      simpa only [w, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
        sub_add_cancel] using (Finset.prod_add (fun i => g i 0 - b i) b univ).symm
    rw [← hall]
    apply sum_subset (filter_subset _ _)
    intro S hS hs
    have hne : ¬ S ⊆ N := fun hsub =>
      hs (mem_filter.mpr ⟨hS, (card_le_card hsub).trans hn⟩)
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hne
    exact prod_eq_zero (mem_univ i) (by simp [hi, hg i hi', hb i hi', hz])
  · rw [zero_mul]
    refine sum_eq_zero fun S hS => ?_
    have hne : ¬ D ⊆ S ∪ N := by
      intro hsub
      have hd : 2*t < D.card := lift_distance h he
      have hh := (card_le_card hsub).trans (card_union_le _ _)
      have := (mem_filter.mp hS).2
      omega
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hne
    rw [mem_union, not_or] at hi'
    exact prod_eq_zero (mem_univ i) (by simp [hi'.1, hb i hi'.2, hi])

end UnitaryQFT.Batch
