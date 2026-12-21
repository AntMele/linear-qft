import UnitaryQFT.Product.Rectangles

/-! Dyadic level sets and weighted rectangular sums. Only the finite
set of occupied levels is used, even for arbitrarily small entries. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Converse
open Finset
open scoped Classical
variable {I J : Type} {D : ℝ}

/-- Pass from sums over subsets to sums with bounded real weights. -/
theorem weighted (s : Finset I) (a x : I → ℝ) {r c : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i ∈ s, |x i| ≤ r)
    (h : ∀ t ⊆ s, |∑ i ∈ t, a i| ≤ c) :
    |∑ i ∈ s, x i * a i| ≤ 2*r*c := by
  let p := fun i => 0 ≤ a i
  have hp := h _ (filter_subset p s)
  have hn := h _ (filter_subset (fun i => ¬p i) s)
  have ha : ∑ i ∈ s, |a i| ≤ 2*c := by
    rw [← sum_filter_add_sum_filter_not s p]
    have h₁ : ∑ i ∈ s with p i, |a i| = ∑ i ∈ s with p i, a i :=
      sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
    have h₂ : ∑ i ∈ s with ¬p i, |a i| = -∑ i ∈ s with ¬p i, a i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => abs_of_neg (not_le.mp (mem_filter.mp hi).2)
    rw [h₁,h₂,two_mul]
    exact add_le_add ((le_abs_self _).trans hp) ((neg_le_abs _).trans hn)
  calc
    _ ≤ ∑ i ∈ s, |x i * a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, r*|a i| := sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; linarith only [mul_le_mul_of_nonneg_left ha hr]

theorem weighted_rect (A : I → J → ℝ) (hD : 0 ≤ D)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ D*√((S.card:ℝ)*T.card))
    (S : Finset I) (T : Finset J) (x : I → ℝ) (y : J → ℝ)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : ∀ i ∈ S, |x i| ≤ r) (hy : ∀ j ∈ T, |y j| ≤ t) :
    |∑ i ∈ S, ∑ j ∈ T, x i * (y j * A i j)| ≤
      2*r*(2*t*(D*√((S.card:ℝ)*T.card))) := by
  simp_rw [← mul_sum]
  apply weighted S _ x hr hx
  intro U hU
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply weighted T _ y ht hy
  intro V hV
  rw [sum_comm]
  apply (rect U V).trans
  gcongr

def level (u : ℝ) : ℤ :=
  if h : u ≠ 0 then (exists_mem_Ico_zpow (abs_pos.mpr h) (by norm_num : (1:ℝ) < 2)).choose
  else 0

theorem limits {u : ℝ} (h : u ≠ 0) :
    (2:ℝ)^level u ≤ |u| ∧ |u| < 2^level u*2 := by
  rw [level,dif_pos h]
  have hs := (exists_mem_Ico_zpow (abs_pos.mpr h) (by norm_num : (1:ℝ) < 2)).choose_spec
  rw [Set.mem_Ico,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at hs
  exact hs

variable [Fintype I] [Fintype J]

def active (x : I → ℝ) := univ.filter fun i => x i ≠ 0
def levels (x : I → ℝ) := (active x).image (fun i => level (x i))
def layer (x : I → ℝ) (k : ℤ) := (active x).filter (fun i => level (x i) = k)
def mass (x : I → ℝ) (k : ℤ) := ∑ i ∈ layer x k, x i ^ 2

theorem mass_pos (x : I → ℝ) (k : ℤ) : 0 ≤ mass x k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem layer_bounds (x : I → ℝ) (k : ℤ) (i : I) (hi : i ∈ layer x k) :
    (2:ℝ)^k ≤ |x i| ∧ |x i| < 2^k*2 := by
  obtain ⟨hu,he⟩ := mem_filter.mp hi
  rw [← he]
  exact limits (mem_filter.mp hu).2

theorem layer_mass (x : I → ℝ) (k : ℤ) :
    ((2:ℝ)^k * √(layer x k).card)^2 ≤ mass x k := by
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  apply le_trans (b := ∑ _i ∈ layer x k, ((2:ℝ)^k)^2) (by simp)
  apply sum_le_sum
  intro i hi
  rw [← sq_abs (x i)]
  exact pow_le_pow_left₀ (by positivity) (layer_bounds x k i hi).1 _

theorem by_layer (x f : I → ℝ) (h : ∀ i, x i = 0 → f i = 0) :
    ∑ i, f i = ∑ k ∈ levels x, ∑ i ∈ layer x k, f i := by
  unfold layer
  rw [sum_fiberwise_of_maps_to (t := levels x) (g := fun i => level (x i))
    (fun i hi => mem_image_of_mem _ hi)]
  exact (sum_subset (subset_univ _) (fun i hi hn => h i (by simpa [active] using hn))).symm

theorem mass_sum (x : I → ℝ) : ∑ k ∈ levels x, mass x k = ∑ i, x i^2 :=
  (by_layer x (fun i => x i^2) (fun _ h => by simp [h])).symm

end UnitaryQFT.Product.Cyclic.Converse
