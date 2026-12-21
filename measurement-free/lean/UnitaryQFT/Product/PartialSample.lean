import UnitaryQFT.Product.FairSample

/-! Simultaneous control of overlapping subsets of independent samples.
The exponent uses the cardinality of each subset separately. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Real
open scoped Classical
variable {A J X : Type} [Fintype A] [Fintype X] [Fintype J] [DecidableEq X]

def subtotal (f : A → ℝ) (r t : ℝ) (S : Finset X) (x : X → A) :=
  exp (r*((∑ i ∈ S, f (x i))-t))

theorem subtotal_sum (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 2*r ≤ 1) (S : Finset X) :
    (∑ x : X → A, subtotal f r t S x) ≤ exp (S.card*(2*r^2)-r*t) * Fintype.card (X → A) := by
  let P := fun (i : X) (a : A) => if i ∈ S then exp (r*f a) else 1
  have he (i : X) : (∑ a, P i a) ≤ (if i ∈ S then exp (2*r^2) else 1) * Fintype.card A := by
    by_cases h : i ∈ S
    · have hu := sum_le_sum (s := univ) (fun a _ => moment r _ hr ht (hf a))
      rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul] at hu
      simpa [P,h,mul_comm] using hu
    · simp [P,h]
  have hu (x : X → A) : subtotal f r t S x =
      (∏ i, P i (x i)) * exp (-(r*t)) := by
    rw [subtotal,mul_sub,sub_eq_add_neg,exp_add,mul_sum,Real.exp_sum]
    simp [P]
  simp_rw [hu]
  rw [← sum_mul,← Fintype.prod_sum P]
  apply (mul_le_mul_of_nonneg_right (prod_le_prod (fun i _ => sum_nonneg
    (fun a _ => by unfold P; split <;> positivity)) (fun i _ => he i)) (exp_pos _).le).trans
  rw [prod_mul_distrib]
  simp [sub_eq_add_neg,exp_add,exp_nat_mul]
  exact le_of_eq (by ring)

omit [DecidableEq X] in
theorem partial_sample [Nonempty A] {N : ℕ} (hN : 0 < N)
    (f : J → A → ℝ) (S : J → Finset X) (hb : ∀ j, N ≤ (S j).card)
    (hf : ∀ j a, |f j a| ≤ 1) (hs : ∀ j, ∑ a, f j a = 0)
    (hc : (Fintype.card J:ℝ) < exp (4*N)) :
    ∃ x : X → A, ∀ j, ∑ i ∈ S j, f j (x i) < 9*√N*√(S j).card := by
  classical
  let r (j : J) := √N / (2*√(S j).card)
  let t (j : J) := 9*√N*√(S j).card
  have hp (j : J) := lt_of_lt_of_le hN (hb j)
  have hr (j : J) : 0 < r j := by have := hp j; unfold r; positivity
  have ht (j : J) : 2*r j ≤ 1 := by
    have := hp j
    unfold r; rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    gcongr
    exact hb j
  have he (j : J) : (S j).card*(2*r j^2)-r j*t j = -(4*(N:ℝ)) := by
    have := hp j
    unfold r t
    field_simp
    simp only [Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)),
      Real.sq_sqrt (by positivity : 0 ≤ ((S j).card:ℝ))]
    ring
  by_contra! h
  have hl (x : X → A) : 1 ≤ ∑ j, subtotal (f j) (r j) (t j) (S j) x := by
    obtain ⟨j,hj⟩ := h x
    apply le_trans _ (single_le_sum (f := fun l => subtotal (f l) (r l) (t l) (S l) x)
      (fun l _ => (exp_pos _).le) (mem_univ j))
    exact Real.one_le_exp_iff.mpr (mul_nonneg (hr j).le (sub_nonneg.mpr hj))
  have hu := sum_le_sum (s := univ) (fun x _ => hl x)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm] at hu
  have hh := hu.trans (sum_le_sum (fun j _ => subtotal_sum _ (hf j) (hs j) _ _ (hr j).le (ht j) (S j)))
  simp_rw [he] at hh
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,Real.exp_neg,← div_eq_mul_inv] at hh
  exact (mul_lt_of_lt_one_left (by positivity) ((div_lt_one (exp_pos _)).mpr hc)).not_ge hh

end UnitaryQFT.Product.Cyclic.Sample
