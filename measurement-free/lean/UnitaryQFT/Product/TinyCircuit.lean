import UnitaryQFT.Product.TinyFlags
import UnitaryQFT.Product.Remainder
import UnitaryQFT.Product.FixedTrial

/-! A circuit for the three flags of a selected Taylor term suffices
for the whole correction. We average once and remove the factor 1/2. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {s p q M g l : ℕ} [NeZero M]

def cost (g : ℕ) := 303*(5*g+6)+300

/-- One step of oblivious amplification suffices at scale 1/2. -/
theorem amplify_half {V : Sq (Shift s)} (hi : IsIso V) {δ : ℝ}
    (h : ApproxBlock ((1/2:ℂ) • V) (5*g+6) δ) :
    ApproxBlock V (cost g) (10*δ) := by
  rw [one_div] at h
  obtain ⟨_,⟨b,hb,U,hU,rfl⟩,hu⟩ := h
  refine ⟨_,⟨b,by unfold cost; omega,_,(amplification_cost hU).mono
    (by unfold cost; omega) (by unfold cost; omega),rfl⟩,?_⟩
  have hn : ‖(2:ℂ)⁻¹ • V‖ ≤ 1/2 := by norm_num [norm_smul]; linarith [iso_op_le hi]
  rw [amplify_cubic (init_iso _) hU.iso]
  have hc := cubic_error (zeroBlock_contract (init_iso (0:Word b)) hU.iso) hn
  rw [cubic_half hi] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem of_selection (hM : M+1 = 2^p) (hp : p = 8*q) (hq : 4 ≤ q)
    (hl : s ≤ 2^q) (hs : p ≤ s) (hl' : l+9 ≤ s) (h : Selection s p q g) :
    Correction s p M q l (cost g) := by
  obtain ⟨t,ht,r,hr,hf⟩ := h
  let f (w : Shift s) := (∑ i, query r (w,i)) / 2^t
  let u (w : Shift s) := turn (correction s p M q w)
  have hbudget := budget (coeff_sum hp hq hl hs)
  have hpoint (w : Shift s) : ‖f w - 1/2 * u w‖ ≤ 3*(1/(2:ℝ)^s) := by
    have htay := (truncation hq hbudget w).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show s ≤ 4*s by omega)))
    have ha := accurate hM hp (by omega) hl hs w
    have hm : ‖(1/2:ℂ)*turn (approx p q w) - (1/2:ℂ)*u w‖ ≤ 1/(2:ℝ)^s := by
      rw [← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(1/2:ℂ)‖ ≤ 1)).trans ha
    refine (norm_sub_le_norm_sub_add_norm_sub _ (series p q w) _).trans ?_
    refine (add_le_add (hr w) (norm_sub_le_norm_sub_add_norm_sub _
      ((1/2:ℂ)*turn (approx p q w)) _)).trans ?_
    linarith only [hm,htay]
  have he : ApproxBlock ((1/2:ℂ) • diagonal u) (5*g+6) (3*(1/(2:ℝ)^s)) := by
    refine ⟨diagonal f,(fair_average hf.diagonal_cost).mono (by omega),?_⟩
    rw [show (1/2:ℂ) • diagonal u = diagonal (fun w => (1/2:ℂ)*u w) by
      ext x y
      by_cases h : x = y <;> simp [h]]
    exact (operator_error_iff _ _ (by positivity)).mp (diagonal_near (by positivity) hpoint)
  have hi : IsIso (diagonal u) := diagonal_iso fun _ => norm_turn _
  obtain ⟨Z,hZ,herr⟩ := amplify_half hi he
  refine ⟨Z,hZ,fun w => ?_⟩
  have hlim : 10*(3*(1/(2:ℝ)^s)) ≤ 1/(2:ℝ)^(l+3) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show l+3+6 ≤ s by omega)
    rw [pow_add] at h
    field_simp
    linarith [show 0 < (2:ℝ)^(l+3) by positivity]
  have hn := (op_norm_iff (Z-diagonal u) (by positivity : 0 ≤ 1/(2:ℝ)^(l+3))).mpr
    (herr.trans hlim) (basis w)
  rw [len_basis, mul_one] at hn
  let v := (Z-diagonal u) *ᵥ basis w
  have hh : ‖v w‖ ≤ len v := by
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact single_le_sum (f:=fun i => ‖v i‖ ^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  simpa only [v,mul_basis,Matrix.sub_apply,diagonal_apply_eq,u] using hh.trans hn

theorem finite_correction (hM : M+1 = 2^p) (hp : p = 8*q) (hq : 4 ≤ q)
    (hl : s ≤ 2^q) (hs : p ≤ s) (hl' : l+9 ≤ s) :
    Correction s p M q l
      (cost (32*s + (3 + 3*tableCost (s+s+32*s)))) :=
  of_selection hM hp hq hl hs hl' (finite_selection hp hq hl hs)

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
