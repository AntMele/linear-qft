import UnitaryQFT.Arithmetic.Gradient

/-! Error of the averaged circuit. After removing the target phase,
a translation permutes the entries. The mean is invariant, so only
a product of two small differences remains. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open Matrix LinearQFT LinearQFT.Circuit Finset Encoding Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {m n g : ℕ}

private theorem unit (i : Word n) : χ i * conj (χ i) = 1 := by
  rw [← χ_sub, sub_self, χ_zero]

private theorem mean_shift (f : Word n → ℂ) (x : Word n) :
    (∑ i, f (x+i)) = ∑ i, f i := Equiv.sum_comp (Equiv.addLeft x) f

private theorem centered (a : Word n → ℂ) (x : Word n) (z : ℂ) :
    mean (fun t => a (x+t) * conj (a t)) - mean (fun t => a t * conj (a t)) =
    mean (fun t => (a (x+t) - a t) * (conj (a t) - conj z)) := by
  simp only [mean,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,mean_shift]
  ring

private theorem unphase (f : Word n → ℂ) (x : Word n) :
    corr f x = χ x * mean (fun t =>
      (f (x+t) * conj (χ (x+t))) * conj (f t * conj (χ t))) := by
  rw [corr,mean,mean,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul,starRingEnd_self_apply,show χ x *
    (f (x+i) * conj (χ (x+i)) * (conj (f i) * χ i)) =
    f (x+i) * conj (f i) * ((χ x * χ i) * conj (χ (x+i))) by ring,
    ← χ_add,unit,mul_one]

theorem corr_error {f : Word n → ℂ} {e : ℝ} {z : ℂ}
    (h : ∀ i, ‖f i - χ i * z‖ ≤ e) (x : Word n) :
    ‖corr f x - χ x * corr f 0‖ ≤ 2*e^2 := by
  let a i := f i * conj (χ i)
  have he (i) : ‖a i - z‖ ≤ e := by
    rw [show a i - z = (f i - χ i * z) * conj (χ i) by
      unfold a; rw [sub_mul,mul_comm (χ i) z,mul_assoc z,unit,mul_one],
      norm_mul,RCLike.norm_conj,norm_χ,mul_one]
    exact h i
  rw [unphase,unphase f 0,χ_zero,one_mul,← mul_sub,norm_mul,norm_χ,one_mul]
  simp only [zero_add]
  rw [centered a x z]
  have hb (t) : ‖(a (x+t) - a t) * (conj (a t) - conj z) - 0‖ ≤ 2*e^2 := by
    rw [sub_zero,norm_mul,← map_sub,RCLike.norm_conj]
    have hd := norm_sub_le_norm_sub_add_norm_sub (a (x+t)) z (a t)
    rw [norm_sub_rev z] at hd
    exact (mul_le_mul (hd.trans (add_le_add (he _) (he _))) (he t) (norm_nonneg _)
      (by linarith [he t,norm_nonneg (a t - z)])).trans (by ring_nf; exact le_rfl)
  simpa only [mean_const,sub_zero] using mean_diff
    (f:=fun t => (a (x+t) - a t) * (conj (a t) - conj z)) (g:=fun _ => 0) hb

theorem corr_scalar {f : Word n → ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (h : ∀ i, ‖f i - χ i‖ ≤ e) :
    ‖corr f 0 - 1‖ ≤ 2*e := by
  unfold corr
  simp only [zero_add]
  conv_lhs => rhs; rw [← mean_const (n:=n) 1]
  apply mean_diff
  intro i
  rw [show f i * conj (f i) - 1 =
    (f i - χ i) * conj (f i) + χ i * conj (f i - χ i) by
    rw [map_sub,sub_mul,mul_sub, unit]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj,norm_χ,one_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hf i)).trans (h i)) (h i)

end UnitaryQFT.Arithmetic
