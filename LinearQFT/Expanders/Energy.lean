import LinearQFT.Expanders.Escape
import LinearQFT.Expanders.Transform

/-! Uniform Poincaré inequality on all the binary tori. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p : ℕ}

theorem distant (a z : ℂ) (ha : 1/16 ≤ ‖a-1‖^2) :
    ‖z‖^2 ≤ 16 * ‖z - a*z‖^2 := by
  rw [norm_sub_rev,← sub_one_mul,norm_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z‖)]

theorem high_control (f : Ket (Point p)) (hf : f 0 = 0) :
    ∑ w, ‖f w‖^2 ≤ (∑ w ∈ low p, ‖f w‖^2) + 16 * ∑ w, ∑ a, diff f w a := by
  unfold low
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hd : ∀ a, diff f w a ≤ ∑ j, diff f w j :=
    fun a => single_le_sum (f := diff f w) (fun j _ => diff_nn f w j) (mem_univ a)
  split
  · exact le_add_of_nonneg_right (by
      exact mul_nonneg (by norm_num) (sum_nonneg (fun a _ => diff_nn f w a)))
  · next h =>
    rw [zero_add]
    by_cases hw : w = 0
    · simp only [hw,hf,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => diff_nn _ _ _)
    by_cases hx : tiny w.1
    · have hy : ¬ tiny w.2 := fun hy => h ⟨hw,hx,hy⟩
      exact (distant _ (f w) (far _ hy)).trans
        (mul_le_mul_of_nonneg_left (hd (.shift false)) (by norm_num))
    · exact (distant _ (f w) (far _ hx)).trans
        (mul_le_mul_of_nonneg_left (hd (.shift true)) (by norm_num))

theorem split_square (x y : ℂ) : ‖x‖^2 ≤ 3/2 * ‖y‖^2 + 3 * ‖x-y‖^2 := by
  have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  nlinarith [sq_nonneg (2*‖x-y‖-‖y‖),pow_le_pow_left₀ (norm_nonneg x) hh 2]

theorem low_control (f : Ket (Point p)) :
    2 * ∑ w ∈ low p, ‖f w‖^2 ≤
      3/2 * (∑ w, ‖f w‖^2) + 6 * ∑ w, ∑ a, diff f w a := by
  let L := low p ×ˢ (univ : Finset Bool)
  have he : ∑ z ∈ L, ‖f (leave z.1 z.2)‖^2 ≤ ∑ w, ‖f w‖^2 := by
    have hu := sum_le_univ_sum_of_nonneg (s := L.image (fun z => leave z.1 z.2))
      (f := fun w => ‖f w‖^2) (fun _ => sq_nonneg _)
    rw [sum_image disjoint_images] at hu
    exact hu
  have h : ∑ z ∈ L, ‖f z.1‖^2 ≤ ∑ z ∈ L,
      (3/2 * ‖f (leave z.1 z.2)‖^2 + 3 * ∑ a, diff f z.1 a) := by
    apply sum_le_sum
    intro z _
    let a := Move.shear (!(slope z.1)) z.2
    have hi : diff f z.1 a ≤ ∑ i, diff f z.1 i :=
      single_le_sum (f := diff f z.1) (fun i _ => diff_nn ..) (mem_univ a)
    simp only [a,diff,dual,Bool.not_not,offset,one_mul] at hi
    exact (split_square _ (f (leave z.1 z.2))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num)))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have two (g : Point p → ℝ) : ∑ z ∈ L, g z.1 = 2 * ∑ x ∈ low p, g x := by
    simp [L,sum_product,← mul_sum]
  rw [two (fun x => ‖f x‖^2),two (fun x => ∑ a, diff f x a)] at h
  have hd := sum_le_univ_sum_of_nonneg (s := low p) (f := fun w => ∑ a, diff f w a)
    (fun _ => sum_nonneg fun _ _ => diff_nn ..)
  linarith

theorem poincare (f : Ket (Point p)) (h : ∑ w, f w = 0) :
    (∑ x, ‖f x‖^2) ≤ 76 * ∑ a, ∑ x, ‖f (step p a x)-f x‖^2 := by
  have hh := high_control (dft f) (dft_zero f h)
  have hl := low_control (dft f)
  rw [← parseval f,← sum_congr rfl (fun a _ => shift_energy f a),sum_comm]
  linarith

end LinearQFT.Expanders
