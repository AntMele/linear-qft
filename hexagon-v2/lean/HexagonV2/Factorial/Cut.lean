import HexagonV2.Factorial.Weights

/-!
# A single cutoff for all the geometric series

The box of side `n` contains every retained vector of lengths once `n ≥ L`.
Every vector omitted from that box has a weight multiplier at least
`2^(2*p*L)` in the reweighted sum. We first use this observation on a
finite box. Sending `n` to infinity then gives the same error bound for
the exact factorials.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open Filter Topology

/-- All samples retained by the common bound on the number of comparisons. -/
def partialSum (p L : ℕ) (j : Fin g → ℕ) : ℂ :=
  (∏ i, keys p (j i)) * (∑ J : Fin g → Word p,
    if (∑ i, (J i).val) < L then ∏ i, series p (j i) (J i).val else 0)

private theorem component_le (x : Fin g → ℕ) (i : Fin g) : x i ≤ ∑ t, x t :=
  single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Reindexing the checked lengths is exact, regardless of the unused high values. -/
theorem partialSum_eq (j : Fin g → ℕ) (hL : L ≤ 2^p) (hn : L ≤ n) :
    partialSum p L j =
      ∑ J : Fin g → Fin n with (∑ i, (J i).val) < L, ∏ i, coef p (j i) (J i).val := by
  rw [partialSum, ← sum_filter, mul_sum]
  let cast (J : Fin g → Fin n) : Fin g → Word p := fun i => (J i).val
  have hv (J : Fin g → Fin n) (h : (∑ i, (J i).val) < L) (i : Fin g) :
      (cast J i).val = (J i).val := ZMod.val_natCast_of_lt
    (((component_le (fun i => (J i).val) i).trans_lt h).trans_le hL)
  symm
  refine sum_bij (fun J _ => cast J) ?_ ?_ ?_ ?_
  · intro J hJ
    have h := (mem_filter.mp hJ).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [hv J h] using h⟩
  · intro J hJ K hK h
    exact funext fun i => Fin.ext ((hv J (mem_filter.mp hJ).2 i).symm.trans
      ((congrArg ZMod.val (congrFun h i)).trans (hv K (mem_filter.mp hK).2 i)))
  · intro K hK
    have h := (mem_filter.mp hK).2
    have hb (i : Fin g) : (K i).val < n :=
      ((component_le (fun i => (K i).val) i).trans_lt h).trans_le hn
    exact ⟨fun i => ⟨(K i).val, hb i⟩, mem_filter.mpr ⟨mem_univ _, h⟩,
      funext fun i => ZMod.natCast_zmod_val (K i)⟩
  · intro J hJ
    simp only [coef, prod_mul_distrib, hv J (mem_filter.mp hJ).2]

private def box (p : ℕ) (j : Fin g → ℕ) (n : ℕ) : ℂ :=
  ∑ J : Fin g → Fin n, ∏ i, coef p (j i) (J i).val

private theorem box_limit (j : Fin g → ℕ) (hp : 1 ≤ p) (hj : ∀ i, j i ≤ 2^p) :
    Tendsto (box p j) atTop (𝓝 (∏ i, 1 / (↑(j i).factorial : ℂ))) := by
  have he (n : ℕ) : box p j n = ∏ i, ∑ l ∈ range n, coef p (j i) l := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.prod_sum (κ:=fun _ => Fin n)
      (fun i l => coef p (j i) l.val)).symm
  simp_rw [show box p j = _ from funext he]
  exact tendsto_finset_prod _ (fun i _ => (coef_hasSum hp (hj i)).tendsto_sum_nat)

private theorem box_weighted (j : Fin g → ℕ) (hp : 1 ≤ p) (hj : ∀ i, j i ≤ 2^p) (n : ℕ) :
    (∑ J : Fin g → Fin n, ∏ i, (2:ℝ)^(2*p*(J i).val) * ‖coef p (j i) (J i).val‖) ≤
      2^(∑ i, j i) := by
  rw [← prod_pow_eq_pow_sum, ← Fintype.prod_sum (κ:=fun _ => Fin n)
    (fun i l => (2:ℝ)^(2*p*l.val) * ‖coef p (j i) l.val‖)]
  exact prod_le_prod (fun _ _ => by positivity) (fun i _ => coef_weighted hp (hj i) n)

private theorem box_error (j : Fin g → ℕ) (hp : 1 ≤ p) (hj : ∀ i, j i ≤ 2^p)
    (hL : L ≤ 2^p) (hn : L ≤ n) :
    ‖partialSum p L j - box p j n‖ ≤ 2^(∑ i, j i) / (2:ℝ)^(2*p*L) := by
  let f (J : Fin g → Fin n) := ∏ i, coef p (j i) (J i).val
  let retain (J : Fin g → Fin n) := (∑ i, (J i).val) < L
  let w (J : Fin g → Fin n) := ∏ i, (2:ℝ)^(2*p*(J i).val) * ‖coef p (j i) (J i).val‖
  have hbox : box p j n = partialSum p L j + ∑ J with ¬retain J, f J := by
    rw [partialSum_eq j hL hn]
    exact (sum_filter_add_sum_filter_not univ retain f).symm
  rw [hbox, sub_add_cancel_left, norm_neg, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ J with ¬retain J, ‖f J‖) * 2^(2*p*L) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ J with ¬retain J, w J := by
      rw [sum_mul]
      refine sum_le_sum fun J hJ => ?_
      have hc : L ≤ ∑ i, (J i).val := le_of_not_gt (mem_filter.mp hJ).2
      unfold w f
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum,
        norm_prod, mul_comm _ (2^(2*p*L):ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left _ hc)) (by positivity)
    _ ≤ ∑ J, w J :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold w; positivity)
    _ ≤ _ := box_weighted j hp hj n

/-- The extra factor `2^k` depends on the total degree, even for many groups. -/
theorem error_bound (j : Fin g → ℕ) (hp : 1 ≤ p) (hj : ∀ i, j i ≤ 2^p) (hL : L ≤ 2^p) :
    ‖partialSum p L j - ∏ i, 1 / (↑(j i).factorial : ℂ)‖ ≤
      (2:ℝ)^(∑ i, j i) / 2^(2*p*L) := by
  exact le_of_tendsto (tendsto_const_nhds.sub (box_limit j hp hj)).norm
    ((eventually_ge_atTop L).mono (fun _ hn => box_error j hp hj hL hn))

/-- The full grouped factorial sampler. The cutoff counts all extra comparisons. -/
theorem error (j : Fin g → ℕ) (hp : 1 ≤ p) (hk : ∑ i, j i ≤ 2^p) (hL : L ≤ 2^p)
    (hcut : 9*2^p ≤ 2*p*L) :
    ‖(∏ i, keys p (j i)) * (∑ J : Fin g → Word p,
        if (∑ i, (J i).val) < L then ∏ i, series p (j i) (J i).val else 0) -
      ∏ i, 1 / (↑(j i).factorial : ℂ)‖ ≤ 1 / 2^(8*2^p) := by
  refine (error_bound j hp (fun i => (component_le j i).trans hk) hL).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end HexagonV2.Factorial
