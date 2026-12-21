import UnitaryQFT.Shifts.SeedSigns

/-!
Weight restriction in Appendix G. The exponential moment at log 2
allows a direct bound for independent, nonidentically distributed bits.
-/

noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT Subword Finset
open scoped Real Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

theorem factor_all (P : I → Law A) (f : I → A → ℝ) :
    (independent P).expect (fun e => ∏ i, f i (e i)) = ∏ i, (P i).expect (f i) := by
  simp only [Law.expect, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (P i).mass a * f i a)).symm

theorem marginal (P : I → Law A) (i : I) (E : A → Prop) :
    (independent P).prob (fun x => E (x i)) = (P i).prob E := by
  let f : I → A → ℝ := fun j x => if j = i then (if E x then 1 else 0) else 1
  have he := factor_all P f
  have hm (j : I) : (P j).expect (f j) = if j = i then (P i).prob E else 1 := by
    by_cases h : j = i
    · simp [Law.expect, f, Law.prob, h, mul_ite]
    · simp [Law.expect, f, h, Law.total]
  simp only [hm, prod_ite_eq', mem_univ, ite_true] at he
  rw [← he, Law.expect, Law.prob]
  exact sum_congr rfl fun x _ => by simp [f, mul_ite]

variable {m : ℕ}

def weight (e : Planes I m) : ℝ := ∑ j, ∑ i, if e j i then (1:ℝ) else 0

def expected (a : Fin m → I → ℝ) : ℝ := ∑ j, ∑ i, (signLaw (a j i)).mass true

private theorem single_moment (P : Law Bool) :
    P.expect (fun b => if b then 2 else 1) ≤ Real.exp (P.mass true) := by
  have h := P.total
  rw [Fintype.sum_bool] at h
  rw [Law.expect,Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false]
  linarith [Real.add_one_le_exp (P.mass true)]

theorem moment (a : Fin m → I → ℝ) :
    (independent (laws a)).expect (fun e => Real.exp (Real.log 2 * weight e)) ≤
      Real.exp (expected a) := by
  let v : Bool → ℝ := fun b => if b then 2 else 1
  have he (b : Bool) : Real.exp (Real.log 2 * (if b then 1 else 0)) = v b := by
    cases b <;> simp [v, Real.exp_log]
  simp only [weight, expected, mul_sum, Real.exp_sum, he]
  rw [factor_all (laws a) (fun _ x => ∏ i, v (x i))]
  simp only [laws, factor_mean _ (fun _ => v)]
  apply prod_le_prod
  · intro j _
    apply prod_nonneg
    intro i _
    exact sum_nonneg fun b _ => mul_nonneg (Law.nonneg _ _)
      (by unfold v; split <;> norm_num)
  · intro j _
    exact prod_le_prod (fun i _ => sum_nonneg fun b _ => mul_nonneg (Law.nonneg _ _)
      (by unfold v; split <;> norm_num)) (fun _ _ => single_moment _)

def tail (L : ℝ) := Real.exp (-(Real.log 2 - 1/2) * L)

theorem weight_tail (a : Fin m → I → ℝ) {L : ℝ} (h : expected a ≤ L/2) :
    (independent (laws a)).prob (fun e => L < weight e) ≤ tail L := by
  rw [tail, show -(Real.log 2 - 1/2) * L = L/2 - Real.log 2 * L by ring,
    Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Law.prob, sum_mul]
  refine le_trans (sum_le_sum ?_) ((moment a).trans (Real.exp_le_exp.mpr h))
  intro e _
  split
  next he =>
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le (Real.log_pos (by norm_num)).le))
      (Law.nonneg _ _)
  next =>
    rw [zero_mul]
    exact mul_nonneg (Law.nonneg _ _) (Real.exp_pos _).le

omit [DecidableEq I] in
theorem weight_small (a : Fin m → I → ℝ) {w : ℕ} (h : ∀ j i, |a j i| ≤ π / 2^w) :
    expected a ≤ (m:ℝ) * Fintype.card I * (π^2 / 4^w) := by
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ => sign_small (h j i)) ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact (mul_assoc _ _ _).symm.le

end UnitaryQFT.Seed
