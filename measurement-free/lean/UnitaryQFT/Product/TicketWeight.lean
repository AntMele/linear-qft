import UnitaryQFT.Product.TinyWeights
import UnitaryQFT.Product.RemainderPad

/-! The acceptance probability after choosing the Taylor degree and its
padded labels. Each live label pays for its address from the power of
two in its denominator. The term of degree zero is accepted surely. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open Finset LinearQFT Taylor
open scoped Real

variable {s p q : ℕ}

def factor (s k : ℕ) : ℕ :=
  if k = 0 then 1 else 2^logSize s * (Fintype.card (Padded s))^k

def excess (j : Terms s p q) :=
  (∑ i, exponent (j.2 i)) - (j.1.val*(3+5*logSize s) + logSize s)

theorem ticket_nonneg (j : Terms s p q) :
    0 ≤ 2 * (factor s j.1.val : ℝ) * ‖amplitude j‖ := by positivity

theorem label_norm (i : Label s p q) :
    ‖(tests s p q).coeff i‖ = 2*π*|coeff i| := by
  simp [tests,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem live_norm (i : Label s p q) (h : coeff i ≠ 0) :
    ‖(tests s p q).coeff i‖ = 2*π / 2^exponent i := by
  rw [label_norm]
  rcases signs s p (offset i) i.2.1.val with he | he | he
  · simp [coeff,he] at h
  · simp [coeff,he,abs_of_pos,div_eq_mul_inv]
  · simp [coeff,he,abs_of_pos,div_eq_mul_inv]

theorem twice_norm (j : Terms s p q) :
    2 * ‖amplitude j‖ =
      (j.1.val.factorial:ℝ)⁻¹ * ∏ i, ‖(tests s p q).coeff (j.2 i)‖ := by
  simp only [amplitude,Correction.weight,BitTests.weight,ShiftTests.atShift,
    norm_mul,norm_prod,norm_inv,Complex.norm_natCast]
  norm_num
  ring

theorem amplitude_zero (j : Terms s p q) (i : Fin j.1.val) (h : coeff (j.2 i) = 0) :
    ‖amplitude j‖ = 0 := by
  have he := twice_norm j
  rw [prod_eq_zero (mem_univ i) (by simp [label_norm,h]),mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem twice_norm_eq (j : Terms s p q) (h : ∀ i, coeff (j.2 i) ≠ 0) :
    2 * ‖amplitude j‖ =
    (2*π)^j.1.val / j.1.val.factorial / 2^(∑ i, exponent (j.2 i)) := by
  rw [twice_norm]
  simp_rw [fun i => live_norm _ (h i)]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← prod_pow_eq_pow_sum]
  ring

theorem exponent_budget (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) (hk : 0 < j.1.val)
    (h : ∀ i, coeff (j.2 i) ≠ 0) :
    j.1.val*(3+5*logSize s) + logSize s ≤ ∑ i, exponent (j.2 i) := by
  have h₀ : 0 < q := by rw [hq,paperWidth]; positivity
  have hb : (logSize s)^2 ≤ q :=
    (Nat.pow_le_pow_right (by omega : 0 < logSize s) (by decide : 2 ≤ 4)).trans
      ((paper_width_bounds (by omega : 1 ≤ s)).2.2.1.trans_eq hq.symm)
  have he (i : Fin j.1.val) : 3 + 6*logSize s ≤ exponent (j.2 i) := by
    have := exponent_floor hp _ (h i)
    nlinarith
  calc
    _ ≤ j.1.val*(3+6*logSize s) := by nlinarith [Nat.le_mul_of_pos_left (logSize s) hk]
    _ = ∑ _ : Fin j.1.val, (3+6*logSize s) := by simp
    _ ≤ _ := sum_le_sum fun i _ => he i

theorem factor_pow {k : ℕ} (hk : 0 < k) :
    (factor s k : ℝ) = 2^(k*(5*logSize s) + logSize s) := by
  rw [factor,if_neg hk.ne',padded_card,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm (5*logSize s),mul_comm,← pow_add]
  norm_num

theorem zero_ticket (j : Terms s p q) (hk : j.1.val = 0) :
    2 * (factor s j.1.val : ℝ) * ‖amplitude j‖ = 1 := by
  have hn : IsEmpty (Fin j.1.val) := hk ▸ inferInstanceAs (IsEmpty (Fin 0))
  rw [mul_comm (2:ℝ),mul_assoc,twice_norm]
  simp [factor,hk]

theorem ticket_eq (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) (h : ∀ i, coeff (j.2 i) ≠ 0) :
    2 * (factor s j.1.val : ℝ) * ‖amplitude j‖ =
      (π/4)^j.1.val / j.1.val.factorial / 2^excess j := by
  rcases Nat.eq_zero_or_pos j.1.val with hk|hk
  · have hn : IsEmpty (Fin j.1.val) := hk ▸ inferInstanceAs (IsEmpty (Fin 0))
    rw [zero_ticket j hk]
    simp [excess,hk]
  have hex : (∑ i, exponent (j.2 i)) =
      j.1.val*(5*logSize s) + logSize s + (3*j.1.val + excess j) := by
    have hb := exponent_budget hp hq hs hl j hk h
    unfold excess
    rw [show j.1.val*(3+5*logSize s) = 3*j.1.val+j.1.val*(5*logSize s) by ring] at *
    omega
  rw [mul_comm (2:ℝ),mul_assoc,twice_norm_eq _ h,factor_pow hk,hex,
    pow_add _ _ (3*j.1.val+excess j),pow_add _ (3*j.1.val),pow_mul,
    show (2*π)^j.1.val = (π/4)^j.1.val*((2:ℝ)^3)^j.1.val by
      rw [← mul_pow]; congr 1; ring]
  field_simp

theorem ticket_le (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) :
    2 * (factor s j.1.val : ℝ) * ‖amplitude j‖ ≤ 1 := by
  by_cases h : ∀ i, coeff (j.2 i) ≠ 0
  · rw [ticket_eq hp hq hs hl j h]
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans ?_
    have hf : 1 ≤ (j.1.val.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    exact (div_le_self (by positivity) hf).trans
      (pow_le_one₀ (by positivity) (by linarith [Real.pi_lt_four]))
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [amplitude_zero j i hi,mul_zero]
    norm_num

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
