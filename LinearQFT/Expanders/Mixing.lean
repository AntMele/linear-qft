import LinearQFT.Expanders.Energy

/-! The squared norm of any mean-zero function contracts by a fixed factor in one step. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p : ℕ}

def mix (f : Point p → ℝ) (x : Point p) := (∑ a, f (step p a x)) / 8

theorem mix_sum (f : Point p → ℝ) : ∑ x, mix f x = ∑ x, f x := by
  simp only [mix,← sum_div]
  rw [sum_comm]
  simp [Equiv.sum_comp]

theorem mix_sub (f : Point p → ℝ) (c : ℝ) (x : Point p) :
    mix (fun y => f y - c) x = mix f x - c := by
  simp [mix,sum_sub_distrib]; ring

theorem local_variance (f : Point p → ℝ) (x : Point p) :
    ∑ a, (f (step p a x) - mix f x)^2 =
      (∑ a, f (step p a x)^2) - 8 * (mix f x)^2 := by
  simp [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,← mul_sum, mix]
  ring

theorem local_energy (f : Point p → ℝ) (x : Point p) :
    ∑ a, (f (step p a x) - f x)^2 ≤ 18 * ∑ a, (f (step p a x) - mix f x)^2 := by
  have he : (f x - mix f x)^2 ≤ ∑ a, (f (step p a x) - mix f x)^2 :=
    single_le_sum (f := fun a => (f (step p a x) - mix f x)^2) (fun _ _ => sq_nonneg _)
      (mem_univ (Move.stay false))
  have hh : ∑ a, (f (step p a x) - f x)^2 ≤
      ∑ a, (2 * (f (step p a x) - mix f x)^2 + 2 * (f x - mix f x)^2) := by
    exact sum_le_sum (fun a _ => by nlinarith [sq_nonneg (f (step p a x)+f x - 2*mix f x)])
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,move_card,nsmul_eq_mul] at hh
  norm_num at hh
  linarith

theorem real_poincare (f : Point p → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, f x^2) ≤ 76 * ∑ a, ∑ x, (f (step p a x)-f x)^2 := by
  have hh := poincare (fun x => (f x:ℂ)) (by simp [← Complex.ofReal_sum,hf])
  simpa only [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,sq_abs] using hh

def decay : ℝ := 1 - 1/20000

theorem decay_pos : 0 < decay := by norm_num [decay]
theorem decay_lt : decay < 1 := by norm_num [decay]

theorem contract (f : Point p → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, mix f x ^ 2 ≤ decay * ∑ x, f x^2 := by
  have hh := sum_le_sum (s := univ) (fun x _ => local_energy f x)
  simp only [local_variance,← mul_sum,sum_sub_distrib] at hh
  rw [sum_comm, sum_comm (f := fun x a => f (step p a x)^2)] at hh
  have he (a : Move) : ∑ x, f (step p a x)^2 = ∑ x, f x^2 :=
    Equiv.sum_comp (step p a) (fun x => f x^2)
  simp only [he,sum_const,card_univ,move_card,nsmul_eq_mul] at hh
  norm_num at hh
  unfold decay
  linarith [real_poincare f hf, show 0 ≤ ∑ x, f x^2 from
    sum_nonneg fun _ _ => sq_nonneg _]

end LinearQFT.Expanders
