import UnitaryQFT.Precision.Probe

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! On input 2^(n−4), the ratio between neighboring odd and even
amplitudes is exp(iπ/8). This identifies the positive eigenstate of
the test, both for the QFT and with the control set to one. -/

variable {n : ℕ}

private theorem cos_identity : Real.cos (Real.pi/8) * Real.sqrt D = 1 := by
  rw [Real.cos_pi_div_eight]
  have hs : 0 ≤ 2+t := by have := t_pos; positivity
  apply (sq_eq_sq₀ (by have := D_pos; positivity) (by norm_num)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt hs,Real.sq_sqrt D_pos.le,one_pow]
  unfold D; linear_combination -(1/2:ℝ) * t_sq

private theorem sin_identity : Real.sin (Real.pi/8) * Real.sqrt D = t-1 := by
  rw [Real.sin_pi_div_eight]
  have ht := t_sq
  have ht' := t_pos
  have hs : 0 ≤ 2-t := by nlinarith
  apply (sq_eq_sq₀ (by have := D_pos; positivity) (by nlinarith)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt hs,Real.sq_sqrt D_pos.le]
  unfold D; linear_combination -(1/2:ℝ) * t_sq

theorem coeff_even : coeff false = χ (1 : Word 4) := by
  have he : χ (1 : Word 4) = Complex.exp (((Real.pi/8:ℝ):ℂ)*Complex.I) := by
    rw [χ_turn,turn,phase,show (1 : Word 4).val = 1 by decide]
    push_cast; ring_nf
  rw [he,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,
    coeff,div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr D_pos).ne')]
  simp only [weight,root,sg_false,Bool.false_eq_true,if_false,mul_one]
  rw [add_mul,mul_right_comm _ Complex.I,← Complex.ofReal_mul,← Complex.ofReal_mul,
    cos_identity,sin_identity,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_one]

theorem coeff_odd : coeff true = χ (-(1 : Word 4)) := by
  rw [χ_neg,←coeff_even]; simp [coeff,weight,root]

/-- Swap 2j with 2j+1. -/
def partner (y : Word n) : Word n :=
  ↑(2*(y.val/2) + (1-y.val%2) : ℕ)

def low (h : 4 ≤ n) : Probe (Word n) where
  wire := (⟨0, by omega⟩ : Fin n)
  flip := partner
  change y := by
    change bit (partner y) 0 = !(bit y 0)
    rw [partner,bit_cast _ (by omega : 0 < n)]
    simp only [bit,Nat.testBit_zero]
    rcases (show y.val % 2 = 0 ∨ y.val % 2 = 1 by omega) with e | e <;> simp [e]
  fixed y j hj := by
    change j ≠ (⟨0, by omega⟩ : Fin n) at hj
    change bit (partner y) j.val = bit y j.val
    rw [partner,bit_cast _ j.isLt]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j.val ≠ 0 from fun e => hj (Fin.ext e))
    rw [bit,hk,Nat.testBit_succ,Nat.testBit_succ]
    congr 1; omega

def controlledLow (h : 4 ≤ n) : Probe (Bool × Word n) where
  wire := .inr (low h).wire
  flip x := (x.1,(low h).flip x.2)
  change x := (low h).change x.2
  fixed x j hj := by
    cases j with
    | inl => rfl
    | inr i => exact (low h).fixed x.2 i (fun e => hj (congrArg Sum.inr e))

theorem ratio (h : 4 ≤ n) (y : Word n) :
    qft n (partner y) (scaled n 4 1) = coeff (bit y 0) * qft n y (scaled n 4 1) := by
  have hx : χ (scaled n 4 1) = χ (1 : Word 4) := by simpa using χ_scaled h 1
  rw [qft_apply,qft_apply]
  cases hy : bit y 0 with
  | false =>
    have he : partner y = y + 1 := by
      rw [partner,show 2*(y.val/2)+(1-y.val%2) = y.val+1 by
        simp [bit,Nat.testBit_zero] at hy; omega]
      simp
    rw [he,mul_add,mul_one,χ_add,hx,coeff_even]; ring
  | true =>
    have he : partner y = y - 1 := by
      have hh : 2*(y.val/2)+(1-y.val%2)+1 = y.val := by
        simp [bit,Nat.testBit_zero] at hy; omega
      apply eq_sub_iff_add_eq.mpr
      rw [partner,←Nat.cast_add_one,hh,ZMod.natCast_zmod_val]
    rw [he,mul_sub,mul_one,sub_eq_add_neg,χ_add,χ_neg,hx,coeff_odd,χ_neg]; ring

theorem qft_pass (h : 4 ≤ n) :
    (low h).op *ᵥ (qft n *ᵥ basis (scaled n 4 1)) = qft n *ᵥ basis (scaled n 4 1) := by
  apply Probe.eigen; intro x; simp only [mul_basis]; exact ratio h x

theorem controlled_pass (h : 4 ≤ n) :
    (controlledLow h).op *ᵥ (ctrl (qft n) *ᵥ basis (true,scaled n 4 1)) =
      ctrl (qft n) *ᵥ basis (true,scaled n 4 1) := by
  apply Probe.eigen
  rintro ⟨b,y⟩
  simp only [mul_basis]
  change ctrl (qft n) (b,partner y) (true,_) = coeff (bit y 0) * ctrl (qft n) (b,y) (true,_)
  cases b <;> simp [ctrl,branches_apply,ratio h]

end UnitaryQFT.Precision
