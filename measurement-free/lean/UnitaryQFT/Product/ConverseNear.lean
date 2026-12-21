import UnitaryQFT.Product.ConverseLevels

/-! For levels within L of each other we use the rectangle bound.
Each level pays for at most 2L+1 other levels. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Converse
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : ℝ}

def window (L : ℕ) (k l : ℤ) := k - L ≤ l ∧ l ≤ k + L

theorem window_symm (L : ℕ) (k l : ℤ) : window L k l ↔ window L l k := by
  unfold window
  omega

theorem window_mass (x : I → ℝ) (s : Finset ℤ) (L : ℕ) :
    (∑ k ∈ levels x, ∑ l ∈ s, if window L k l then mass x k else 0) ≤
      (2*(L:ℝ)+1) * ∑ i, x i^2 := by
  rw [← mass_sum,mul_sum]
  apply sum_le_sum
  intro k _
  have hc : #(s.filter (window L k)) ≤ 2*L+1 := by
    apply (card_le_card (s := s.filter (window L k)) (t := Icc (k-L) (k+L))
      (fun l hl => mem_Icc.mpr (mem_filter.mp hl).2)).trans
    rw [Int.card_Icc]
    omega
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mass_pos _ _)

theorem rectangle_levels (A : I → J → ℝ) (hD : 0 ≤ D)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ D*√((S.card:ℝ)*T.card))
    (x : I → ℝ) (y : J → ℝ) (k l : ℤ) :
    |∑ i ∈ layer x k, ∑ j ∈ layer y l, x i * (y j * A i j)| ≤
      8*D*(mass x k + mass y l) := by
  apply (weighted_rect A hD rect _ _ x y (r := 2^k*2) (t := 2^l*2)
    (by positivity) (by positivity)
    (fun i hi => (layer_bounds x k i hi).2.le)
    (fun j hj => (layer_bounds y l j hj).2.le)).trans
  rw [Real.sqrt_mul (by positivity)]
  let a := (2:ℝ)^k * √(layer x k).card
  let b := (2:ℝ)^l * √(layer y l).card
  have he : 2*a*b ≤ mass x k + mass y l := by
    apply le_trans _ (add_le_add (layer_mass x k) (layer_mass y l))
    change 2*a*b ≤ a^2+b^2
    nlinarith only [sq_nonneg (a-b)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*D))
  exact le_of_eq (by unfold a b; ring)

theorem regroup (x : I → ℝ) (y : J → ℝ) (B : I → J → ℝ)
    (hx : ∀ i j, x i = 0 → B i j = 0) (hy : ∀ i j, y j = 0 → B i j = 0) :
    ∑ i, ∑ j, B i j =
      ∑ k ∈ levels x, ∑ l ∈ levels y, ∑ i ∈ layer x k, ∑ j ∈ layer y l, B i j := by
  rw [by_layer x (fun i => ∑ j, B i j) (fun i hi => sum_eq_zero fun j _ => hx i j hi)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s := levels y)]
  exact sum_congr rfl (fun i _ => by_layer y _ (hy i))

def close (L : ℕ) (u v z : ℝ) :=
  if window L (level u) (level v) then u * (v * z) else 0

theorem near (A : I → J → ℝ) (hD : 0 ≤ D)
    (rect : ∀ S : Finset I, ∀ T : Finset J,
      |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ D*√((S.card:ℝ)*T.card))
    (L : ℕ) (x : I → ℝ) (y : J → ℝ) :
    |∑ i, ∑ j, close L (x i) (y j) (A i j)| ≤
      8*D*((2*(L:ℝ)+1)*∑ i,x i^2 + (2*(L:ℝ)+1)*∑ j,y j^2) := by
  rw [regroup x y (fun i j => close L (x i) (y j) (A i j))
    (by intros; simp_all only [close,zero_mul,ite_self])
    (by intros; simp_all only [close,zero_mul,mul_zero,ite_self])]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (window_mass x (levels y) L) (window_mass y (levels x) L))
    (by positivity : 0 ≤ 8*D))
  rw [sum_comm (s := levels y),← sum_add_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← sum_add_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro l _
  have h (i : I) (hi : i ∈ layer x k) (j : J) (hj : j ∈ layer y l) :
      close L (x i) (y j) (A i j) =
      if window L k l then x i * (y j * A i j) else 0 := by
    rw [close,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (h i hi))]
  by_cases hw : window L k l
  · simpa only [hw,(window_symm L k l).mp hw,ite_true] using rectangle_levels A hD rect x y k l
  · have hn := mt (window_symm L l k).mp hw
    simp [hw,hn]

end UnitaryQFT.Product.Cyclic.Converse
