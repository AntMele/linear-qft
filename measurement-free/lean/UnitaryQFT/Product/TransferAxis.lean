import UnitaryQFT.Product.Autocorrelation
import UnitaryQFT.Product.MaskActive
import LinearQFT.Expanders.Frequency

/-! Appendix G.4. The Fourier kernel of a uniform signed representative.
We estimate the displacement by translations through 2^j. Only words
that wrap can contribute to the mean squared translation error. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Cyclic.Sample
open scoped Real ComplexConjugate
variable {M p D : ℕ} [NeZero M]

def axis (f : ZMod M → ℂ) (v : ZMod M) :=
  ft (Equiv.neg _) f v / (M:ℂ)

def prob (f : ZMod M → ℂ) (v : ZMod M) := ‖axis f v‖^2

theorem prob_nonneg (f : ZMod M → ℂ) (v : ZMod M) : 0 ≤ prob f v := sq_nonneg _

theorem prob_sum (f : ZMod M → ℂ) :
    ∑ v, prob f v = (∑ t, ‖f t‖^2) / M := by
  simp only [prob,axis,norm_div,Complex.norm_natCast,div_pow,← sum_div,parseval]
  have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  field_simp

theorem prob_total {f : ZMod M → ℂ} (hf : ∀ t, ‖f t‖ = 1) :
    ∑ v, prob f v = 1 := by
  rw [prob_sum]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp [hf,ZMod.card,hM]

theorem prob_shift (f : ZMod M → ℂ) (h : ZMod M) (z : ℂ) :
    ∑ v, prob f v * ‖ZMod.stdAddChar (h*v)-z‖^2 =
    (∑ t, ‖f (t+h) - z*f t‖^2) / M := by
  rw [← prob_sum (fun t => f (t+h) - z*f t)]
  refine sum_congr rfl fun v _ => ?_
  have hft : ft (Equiv.neg (ZMod M)) (fun t => f (t+h) - z*f t) v =
      (ZMod.stdAddChar (h*v)-z) * ft (Equiv.neg _) f v := by
    have hu := ft_shift (Equiv.neg (ZMod M)) f (-h) v
    have hm : f ∘ move (Equiv.neg (ZMod M)) (-h) = fun t => f (t+h) := by
      funext t
      simp [move,add_comm]
    rw [hm,neg_mul,neg_neg] at hu
    rw [sub_mul,← hu]
    simp only [ft,Finset.mul_sum,mul_sub,sum_sub_distrib,mul_left_comm z]
  rw [prob,prob,axis,axis,hft,mul_div_assoc,norm_mul,mul_pow,mul_comm]

theorem wraps (h : ZMod M) :
    (univ.filter fun t : ZMod M => M ≤ t.val+h.val).card ≤ h.val := by
  let S := univ.filter fun t : ZMod M => M ≤ t.val+h.val
  have he : S.image (fun t => (t+h).val) ⊆ range h.val := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rw [mem_range,ZMod.val_add_of_le (mem_filter.mp ht).2]
    have hh := (mem_filter.mp ht).2
    have := ZMod.val_lt t
    omega
  have inj : Function.Injective (fun t : ZMod M => (t+h).val) :=
    fun _ _ e => add_right_cancel (ZMod.val_injective M e)
  simpa only [card_image_of_injective S inj,card_range] using card_le_card he

theorem translation_bound (f : ZMod M → ℂ) (hf : ∀ t, ‖f t‖ = 1)
    (h : ZMod M) (z : ℂ) (hz : ‖z‖ = 1)
    (good : ∀ t : ZMod M, t.val+h.val < M → f (t+h) = z*f t) :
    ∑ v, prob f v * ‖ZMod.stdAddChar (h*v)-z‖^2 ≤ 4*h.val/M := by
  rw [prob_shift]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ t : ZMod M, if M ≤ t.val+h.val then (4:ℝ) else 0 := by
      refine sum_le_sum fun t _ => ?_
      split_ifs with he
      · have hb := norm_sub_le (f (t+h)) (z*f t)
        rw [norm_mul,hf,hz,hf] at hb
        nlinarith [norm_nonneg (f (t+h)-z*f t)]
      · simp [good t (lt_of_not_ge he)]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast wraps h) (by norm_num)

theorem lower (hD : 0 < D) (x : ZMod M) (hx : M ≤ D * mag x) :
    4/D ≤ ‖ZMod.stdAddChar x - 1‖ := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hc : ZMod.stdAddChar x = turn (x.val / (M:ℝ)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast,turn,phase]
    push_cast
    ring_nf
  have he : mag x ≤ x.val ∧ mag x+x.val ≤ M := by
    have := ZMod.val_lt x
    rw [mag,ZMod.valMinAbs_def_pos]
    split <;> omega
  have hh : 1/(D:ℝ) ≤ mag x / (M:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm,one_mul,mul_comm (mag x : ℝ)]
    exact_mod_cast hx
  have hh' : (mag x:ℝ)/M ≤ 1 - (x.val:ℝ)/M := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hm,one_mul]
    exact_mod_cast he.2
  rw [hc,← Complex.norm_conj, map_sub, map_one,turn,← phase_neg,← mul_neg,
    show (4:ℝ)/D = 4*(1/D) by ring]
  exact chord_lower _ _ (by positivity)
    (hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast he.1) hm.le)) (hh.trans hh')

theorem near_upper (x : Word p) : ‖χ x - 1‖ ≤ 8*Mask.near x := by
  have he : |(x.valMinAbs:ℝ)/(2:ℝ)^p| = Mask.near x := by
    simp [Mask.near, mag, abs_div]
  have hc : χ x = turn ((x.valMinAbs:ℝ)/(2:ℝ)^p) := by
    simpa using Expanders.χ_int x.valMinAbs p
  rw [hc]
  refine (turn_small _).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Mask.near_nonneg x)

end UnitaryQFT.Product.Transfer
