import LinearQFT.Probability.Finite

/-!
A finite proof of the binary relative-entropy Chernoff bound.
Use the two likelihood ratios t/q and (1−t)/(1−q). Their average is at
most one when the true success probability is at most q < t.
-/

noncomputable section
namespace LinearQFT
open Finset
open scoped Classical

def relEntropy (t q : ℝ) :=
  t * Real.log (t/q) + (1-t) * Real.log ((1-t)/(1-q))

theorem relEntropy_pos {q t : ℝ} (hq : 0 < q) (hqt : q < t) (ht : t < 1) :
    0 < relEntropy t q := by
  have ht0 := hq.trans hqt
  have hq1 := sub_pos.mpr (hqt.trans ht)
  have ht1 := sub_pos.mpr ht
  have hA := Real.log_lt_sub_one_of_pos (div_pos hq ht0)
    (ne_of_lt ((div_lt_one ht0).mpr hqt))
  have hB := Real.log_le_sub_one_of_pos (div_pos hq1 ht1)
  have ha := mul_lt_mul_of_pos_left hA ht0
  have hb := mul_le_mul_of_nonneg_left hB ht1.le
  rw [Real.log_div hq.ne' ht0.ne', mul_sub t (q/t), mul_div_cancel₀ _ ht0.ne'] at ha
  rw [Real.log_div hq1.ne' ht1.ne', mul_sub (1-t) ((1-q)/(1-t)),
      mul_div_cancel₀ _ ht1.ne'] at hb
  rw [relEntropy, Real.log_div ht0.ne' hq.ne', Real.log_div ht1.ne' hq1.ne']
  linarith

namespace Law

variable {A : Type} [Fintype A] {q t : ℝ}

theorem likelihood_mean (P : Law A) (E : A → Prop) (hP : P.prob E ≤ q)
    (hq : 0 < q) (hqt : q < t) (ht : t < 1) :
    P.expect (fun a => if E a then t/q else (1-t)/(1-q)) ≤ 1 := by
  have hq1 := sub_pos.mpr (hqt.trans ht)
  have hdiff : 0 ≤ t/q - (1-t)/(1-q) := by
    rw [sub_nonneg, div_le_div_iff₀ hq1 hq]
    nlinarith
  have he : P.expect (fun a => if E a then t/q else (1-t)/(1-q)) =
      P.prob E * (t/q - (1-t)/(1-q)) + (1-t)/(1-q) := by
    conv => rhs; rhs; rw [← one_mul ((1-t)/(1-q))]; lhs; rw [← P.total]
    rw [expect, prob, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : E x <;> simp [h]
    ring
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_right hP hdiff) le_rfl).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem markov (P : Law A) (E : A → Prop) (f : A → ℝ)
    (h0 : ∀ a, 0 ≤ f a) (hm : P.expect f ≤ 1)
    {z : ℝ} (h : ∀ a, E a → Real.exp z ≤ f a) :
    P.prob E ≤ Real.exp (-z) := by
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), prob, sum_mul]
  refine (sum_le_sum ?_).trans hm
  intro a _
  by_cases ha : E a
  · rw [if_pos ha]
    exact mul_le_mul_of_nonneg_left (h a ha) (P.nonneg _)
  · rw [if_neg ha, zero_mul]
    exact mul_nonneg (P.nonneg a) (h0 a)

theorem chernoff (P : Law A) (E : A → Prop) (m : ℕ)
    (hP : P.prob E ≤ q) (hq : 0 < q) (hqt : q < t) (ht : t < 1) :
    (P.iid (Fin m)).prob (fun x =>
      t * m ≤ ∑ i, if E (x i) then (1:ℝ) else 0) ≤
      Real.exp (-(m * relEntropy t q)) := by
  have ht0 := hq.trans hqt
  have hq1 := sub_pos.mpr (hqt.trans ht)
  have ht1 := sub_pos.mpr ht
  let f : A → ℝ := fun a => if E a then t/q else (1-t)/(1-q)
  have hf (a : A) : 0 < f a := by
    unfold f
    split
    · exact div_pos ht0 hq
    · exact div_pos ht1 hq1
  apply markov _ _ (fun x => ∏ i : Fin m, f (x i))
    (fun x => prod_nonneg (fun _ _ => (hf _).le))
  · rw [factor P (fun (_ : Fin m) => f)]
    apply prod_le_one
    · exact fun _ _ => sum_nonneg fun a _ => mul_nonneg (P.nonneg _) (hf a).le
    · exact fun _ _ => P.likelihood_mean E hP hq hqt ht
  · intro x hx
    have hu : (1-t)/(1-q) ≤ t/q := by
      rw [div_le_div_iff₀ hq1 hq]
      nlinarith
    have hl := sub_nonneg.mpr (Real.log_le_log (div_pos ht1 hq1) hu)
    have hlog (i : Fin m) : Real.log (f (x i)) =
        (if E (x i) then (1:ℝ) else 0) * (Real.log (t/q) - Real.log ((1-t)/(1-q))) +
          Real.log ((1-t)/(1-q)) := by
      by_cases h : E (x i) <;> simp [f, h]
    rw [show (∏ i : Fin m, f (x i)) =
        Real.exp (∑ i : Fin m, Real.log (f (x i))) by
      rw [Real.exp_sum]
      exact prod_congr rfl fun _ _ => (Real.exp_log (hf _)).symm]
    rw [Real.exp_le_exp]
    simp only [hlog, sum_add_distrib, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, relEntropy]
    linarith [mul_le_mul_of_nonneg_right hx hl]

end Law
end LinearQFT
