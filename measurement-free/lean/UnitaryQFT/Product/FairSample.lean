import UnitaryQFT.Product.LiftSpectrum

/-! A finite sampling argument. All sums are over finite sets. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Real
open scoped Classical
variable {A J : Type} [Fintype A] [Fintype J] {d : ℕ}

theorem moment (r x : ℝ) (hr : 0 ≤ r) (ht : 2*r ≤ 1) (hx : |x| ≤ 1) :
    exp (r*x) ≤ exp (2*r^2) + r*x := by
  let z := r*x
  have he : |z| ≤ r := by
    rw [show z = r*x from rfl,abs_mul,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hx
  have hq : z^2 ≤ r^2 := by rw [← sq_abs z]; gcongr
  have hz : z ≤ r := (le_abs_self z).trans he
  have hu : 1 - z ≤ exp (-z) := by simpa [sub_eq_add_neg,add_comm] using add_one_le_exp (-z)
  have hl : exp z * (1-z) ≤ 1 := by
    simpa [← Real.exp_add] using mul_le_mul_of_nonneg_left hu (exp_pos z).le
  show exp z ≤ exp (2*r^2) + z
  apply le_trans _ (add_le_add_right (add_one_le_exp _) _)
  apply le_of_mul_le_mul_right _ (show 0 < 1-z by linarith)
  nlinarith only [hl,hq,mul_le_mul_of_nonneg_left (show 2*z ≤ 1 by linarith) (sq_nonneg r)]

def score (f : A → ℝ) (r t : ℝ) (x : Fin d → A) := exp (r*((∑ i, f (x i))-t))

private theorem sum_bound (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 2*r ≤ 1) :
    (∑ x : Fin d → A, score f r t x) ≤ exp (d*(2*r^2)-r*t) * Fintype.card (Fin d → A) := by
  have he : (∑ a, exp (r*f a)) ≤ exp (2*r^2) * Fintype.card A := by
    have hu := sum_le_sum (s := univ) (fun a _ => moment r _ hr ht (hf a))
    rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul] at hu
    simpa [mul_comm] using hu
  have hu (x : Fin d → A) : score f r t x =
      (∏ i, exp (r*f (x i))) * exp (-(r*t)) := by
    rw [score,mul_sub,sub_eq_add_neg,exp_add,mul_sum,Real.exp_sum]
  simp_rw [hu]
  rw [← sum_mul,← Fintype.prod_sum (fun (_ : Fin d) a => exp (r*f a)),prod_const,
    card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he d) (exp_pos _).le).trans
  rw [mul_pow,← Real.exp_nat_mul,sub_eq_add_neg,exp_add,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact le_of_eq (by ring)

/-- A list of d samples controls all the prescribed zero-mean tests. -/
theorem simultaneous [Nonempty A] (f : J → A → ℝ)
    (hf : ∀ j a, |f j a| ≤ 1) (hs : ∀ j, ∑ a, f j a = 0)
    (r t : ℝ) (hr : 0 < r) (ht : 2*r ≤ 1)
    (hc : (Fintype.card J:ℝ) * exp (d*(2*r^2)-r*t) < 1) :
    ∃ x : Fin d → A, ∀ j, ∑ i, f j (x i) < t := by
  by_contra! h
  have hl (x : Fin d → A) : 1 ≤ ∑ j, score (f j) r t x := by
    obtain ⟨j,hj⟩ := h x
    apply le_trans _ (single_le_sum (f := fun l => score (f l) r t x)
      (fun l _ => (exp_pos _).le) (mem_univ j))
    exact Real.one_le_exp_iff.mpr (mul_nonneg hr.le (sub_nonneg.mpr hj))
  have hu := sum_le_sum (s := univ) (fun x _ => hl x)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm] at hu
  have hh := hu.trans (sum_le_sum (fun j _ => sum_bound (d := d) _ (hf j) (hs j) r t hr.le ht))
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hh
  exact (mul_lt_of_lt_one_left (by positivity) hc).not_ge hh

end UnitaryQFT.Product.Cyclic.Sample
