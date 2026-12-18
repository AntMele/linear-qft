import LinearQFT.Expanders.Product

/-! For a fixed label each walk is a permutation, so the endpoint and the label recover the column. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p r : ℕ}

def cluster (S : Finset (Column p r)) (j : Axis) (y : Point p) : Finset (Label r) :=
  univ.filter (fun t => ((walk p (t j)).symm y,t) ∈ S)

def heavy (S : Finset (Column p r)) (j : Axis) : Finset (Point p) :=
  univ.filter (fun y => Local.radius * slots r < ((cluster S j y).card:ℝ))

theorem cluster_sum (S : Finset (Column p r)) (j : Axis) (f : Point p → ℝ) :
    ∑ y, (cluster S j y).card * f y = ∑ z ∈ S, f (endpoint j z) := by
  let e : Column p r ≃ Point p × Label r :=
    ⟨fun z => (endpoint j z,z.2),fun w => ((walk p (w.2 j)).symm w.1,w.2),
      by intro z; simp [endpoint],by intro z; simp [endpoint]⟩
  have he : ∑ z : Column p r, (if z ∈ S then f (endpoint j z) else 0) =
      ∑ w : Point p × Label r, if ((walk p (w.2 j)).symm w.1,w.2) ∈ S then f w.1 else 0 := by
    refine Fintype.sum_equiv e _ _ fun z => ?_
    simp [e,endpoint]
  rw [sum_ite_mem,univ_inter,Fintype.sum_prod_type] at he
  rw [he]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter]
  change _ = ∑ _ ∈ cluster S j y, f y
  rw [sum_const,nsmul_eq_mul]

theorem cluster_card (S : Finset (Column p r)) (j : Axis) :
    ∑ y, ((cluster S j y).card:ℝ) = S.card := by
  simpa using cluster_sum S j (fun _ => 1)

theorem heavy_bound (S : Finset (Column p r)) (j : Axis) :
    (heavy S j).card * (Local.radius * slots r) ≤ (S.card:ℝ) := by
  rw [← cluster_card S j, ← hit_sum, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [hit]
  split
  · next hy => rw [one_mul]; exact (mem_filter.mp hy).2.le
  · rw [zero_mul]; positivity

theorem heavy_density (S : Finset (Column p r)) (j : Axis)
    (hs : (S.card:ℝ) ≤ μ * Fintype.card (Column p r)) :
    ((heavy S j).card:ℝ) ≤ (Local.radius/4096)*area p := by
  have hh := (heavy_bound S j).trans hs
  rw [show Fintype.card (Column p r) = Fintype.card (Point p) * slots r from
    Fintype.card_prod _ _] at hh
  rw [Nat.cast_mul,μ] at hh
  have hu := Local.radius_pos
  have hv := slots_pos r
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Local.radius*slots r by positivity)
  unfold area
  exact hh.trans_eq (by ring)

end LinearQFT.Expanders
