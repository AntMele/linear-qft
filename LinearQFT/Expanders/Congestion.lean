import LinearQFT.Expanders.Clusters

/-! Bound pairs of crowded endpoints using contraction for the torus walk. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p r : ℕ} (S : Finset (Column p r)) (hr : decay^r ≤ Local.radius/4096)
  (hs : (S.card:ℝ) ≤ μ * Fintype.card (Column p r))

def visit (S : Finset (Column p r)) (z : Column p r) (j : Axis) :=
  hit (heavy S j) (endpoint j z)

theorem visit_nn (z : Column p r) (j : Axis) : 0 ≤ visit S z j := by
  unfold visit hit
  split <;> norm_num

def load (S : Finset (Column p r)) (z : Column p r) := ∑ j, visit S z j

include hr hs

theorem single_endpoint (j : Axis) :
    slots r * (∑ x, iterate (hit (heavy S j)) r x ^ 2) ≤ (S.card:ℝ)/2048 := by
  let H := heavy S j
  have ha := area_pos p
  have h : (H.card:ℝ)^2 / area p ≤ (Local.radius/4096) * H.card := by
    rw [div_le_iff₀ ha,sq]
    exact (mul_le_mul_of_nonneg_right (heavy_density S j hs) (Nat.cast_nonneg _)).trans_eq
      (by unfold H; ring)
  have he : ∑ x, iterate (hit H) r x ^ 2 ≤ Local.radius / 2048 * H.card := by
    have hh := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) H.card)
    linarith [hit_bound H r]
  calc
    _ ≤ (slots r:ℝ) * (Local.radius / 2048 * H.card) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = H.card * (Local.radius * slots r) / 2048 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (heavy_bound S j) (by norm_num)

theorem joint_endpoints {i j : Axis} (h : i ≠ j) :
    ∑ z ∈ S, visit S z i * visit S z j ≤ (S.card:ℝ)/2048 := by
  have he := sum_le_univ_sum_of_nonneg (s := S) (f := fun z => visit S z i * visit S z j)
    (fun z => mul_nonneg (visit_nn _ _ _) (visit_nn _ _ _))
  apply he.trans
  unfold visit
  rw [pair_walks h]
  let f := iterate (hit (heavy S i)) r
  let g := iterate (hit (heavy S j)) r
  have hh : ∑ x, f x * g x ≤ ∑ x, (f x ^ 2 + g x ^ 2) / 2 :=
    sum_le_sum (fun x _ => by nlinarith [sq_nonneg (f x-g x)])
  rw [← sum_div,sum_add_distrib] at hh
  have hf : slots r * (∑ x, f x^2) ≤ (S.card:ℝ)/2048 := single_endpoint S hr hs i
  have hg : slots r * (∑ x, g x^2) ≤ (S.card:ℝ)/2048 := single_endpoint S hr hs j
  change slots r * (∑ x, f x*g x) ≤ _
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (slots r))]

theorem off_diagonal (i j : Axis) :
    ∑ z ∈ S, (if i = j then 0 else visit S z i * visit S z j) ≤ (S.card:ℝ)/2048 := by
  by_cases h : i = j
  · simp [h]; positivity
  · simpa only [if_neg h] using joint_endpoints S hr hs h

end LinearQFT.Expanders
