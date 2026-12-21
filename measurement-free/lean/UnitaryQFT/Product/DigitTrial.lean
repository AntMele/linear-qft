import UnitaryQFT.Product.DigitTrialData
import UnitaryQFT.Product.DigitExcess

/-! For fixed digit positions the last draw has the desired probability
up to dyadic rounding. Averaging over the positions leaves the error
from truncating the binary expansions. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Encoding
open scoped Real Classical
variable {s p q : ℕ}

theorem trial_zero (j : Terms s p q) (hj : j.1.val = 0) (z : Coins s q) : trial j z := by
  obtain ⟨⟨k,hk⟩,v⟩ := j
  change k = 0 at hj
  subst k
  simpa [trial,trialPower,digitPass,digitPower,lowDraw,excess] using ZMod.val_lt z.2

private theorem fixed_digits (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) (h : ∀ i, coeff (j.2 i) ≠ 0)
    (z : Digits s (degree s q)) :
    |sampleMean (fun x => trial j (z,x)) -
      digitWeight j.1.val z * 2^(2*j.1.val*(logSize s+6)) / 2^excess j| ≤ 1/(2:ℝ)^(32*s) := by
  by_cases hd : digitPass j.1.val z
  · have he : digitWeight j.1.val z * 2^(2*j.1.val*(logSize s+6)) / 2^excess j =
        1/(2:ℝ)^trialPower j z := by
      rw [digitWeight,if_pos hd,div_mul_eq_mul_div,one_mul,div_div,
        div_eq_div_iff (by positivity) (by positivity)]
      rw [one_mul,← pow_add,← pow_add]
      congr 1
      unfold trialPower
      have := excess_charge hp hq hs hl j h
      omega
    rw [he]
    rw [show (fun x => trial j (z,x)) = lowDraw (L:=32*s) (trialPower j z) from
      funext fun x => propext ⟨fun hh => hh.2.2, fun hh => ⟨h,hd,hh⟩⟩]
    exact lowDraw_error (trialPower j z) (32*s)
  · simp [sampleMean,trial,hit,digitWeight,hd]

private theorem avg_error {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (f : X × Y → Prop) (g : X → ℝ) (e : ℝ)
    (h : ∀ x, |sampleMean (fun y => f (x,y)) - g x| ≤ e) :
    |sampleMean f - (∑ x, g x)/(Fintype.card X:ℝ)| ≤ e := by
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hf : sampleMean f = (∑ x, sampleMean (fun y => f (x,y))) / Fintype.card X := by
    simp only [sampleMean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
    ring
  rw [hf,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  exact (abs_sum_le_sum_abs _ _).trans (by simpa [mul_comm] using (sum_le_sum (s:=univ) (fun x _ => h x)))

theorem trial_error (hp : p = 8*q) (hq : q = paperWidth s) (h₀ : 4 ≤ q) (hs : p ≤ s)
    (hl : 4 ≤ logSize s) (j : Terms s p q) :
    |sampleMean (trial j) - 2 * (factor s j.1.val:ℝ) * ‖amplitude j‖| ≤
      1/(2:ℝ)^(29*s) := by
  by_cases h : ∀ i, coeff (j.2 i) ≠ 0
  · have hk : j.1.val ≤ degree s q := Nat.le_of_lt_succ j.1.isLt
    have hk' : degree s q ≤ s :=
      Nat.div_le_of_le_mul (by nlinarith)
    have ht := avg_error (trial j) _ _ (fixed_digits hp hq hs hl j h)
    rw [← sum_div,div_right_comm,digit_padded hk] at ht
    have hd := digit_bound (by omega : 1 ≤ s) (hk.trans hk')
    have he : |(∑ z : Digits s j.1.val, digitWeight j.1.val z) -
        (π/4)^j.1.val / j.1.val.factorial| ≤ 1/(2:ℝ)^(32*s) :=
      abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2,show 0 ≤ 1/(2:ℝ)^(32*s) by positivity]⟩
    rw [ticket_eq hp hq hs hl j h]
    refine (abs_sub_le _ _ _).trans ((add_le_add ht (d:=1/(2:ℝ)^(32*s)) ?_).trans ?_)
    · rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^excess j)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans he
    · rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show (1+1:ℝ) = 2^1 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hb := h
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    have hu : ∀ z, ¬ trial j z := fun _ hz => h hz.1
    simp [sampleMean,hit,hu,amplitude_zero j i hi]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
