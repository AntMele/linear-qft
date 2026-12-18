import LinearQFT.Expanders.Congestion

/-! At least thirty of the thirty-two incidences per column are light on average. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p r : ℕ} (S : Finset (Column p r))

def cross (S : Finset (Column p r)) (z : Column p r) (i j : Axis) :=
  if i = j then 0 else visit S z i * visit S z j

theorem single_load (z : Column p r) :
    load S z ≤ 1 + ∑ i, ∑ j, cross S z i j := by
  have he (i j : Axis) :
      cross S z i j = visit S z i * visit S z j - (if i = j then visit S z i else 0) := by
    by_cases h : i = j
    · subst j
      simp only [cross,ite_true,visit,hit]
      split <;> norm_num
    · simp [cross,h]
  simp only [he,sum_sub_distrib,Fintype.sum_ite_eq,← mul_sum,← sum_mul]
  unfold load
  nlinarith [sq_nonneg ((∑ i, visit S z i)-1)]

variable (hr : decay^r ≤ Local.radius/4096)
  (hs : (S.card:ℝ) ≤ μ * Fintype.card (Column p r))
include hr hs

theorem total_load :
    ∑ z ∈ S, load S z ≤ 2 * S.card := by
  have he : ∑ i, ∑ j, ∑ z ∈ S, cross S z i j ≤ ∑ _ : Axis, ∑ _ : Axis, (S.card:ℝ)/2048 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => off_diagonal S hr hs i j
  have hh := sum_le_sum (s := S) (fun z _ => single_load S z)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm (s := S)] at hh
  have hi (i : Axis) : ∑ z ∈ S, ∑ j, cross S z i j = ∑ j, ∑ z ∈ S, cross S z i j :=
    sum_comm
  simp only [hi] at hh
  norm_num [Axis] at he
  linarith [Nat.cast_nonneg (α := ℝ) S.card]

theorem light_mass :
    30 * (S.card:ℝ) ≤ ∑ j, ∑ y,
      (cluster S j y).card * (1-hit (heavy S j) y) := by
  simp only [cluster_sum S _ (fun y => 1-hit _ y)]
  rw [sum_comm]
  have he (z : Column p r) : ∑ j, (1-hit (heavy S j) (endpoint j z)) = 32 - load S z := by
    simp [load,visit,sum_sub_distrib,Axis]
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith [total_load S hr hs]

end LinearQFT.Expanders
