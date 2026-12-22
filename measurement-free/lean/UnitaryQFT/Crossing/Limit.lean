import UnitaryQFT.Crossing.Finite

/-! We bound the omitted geometric tails before summing over the ordered indices. The extra factor 2^p pays for one index at each occurrence of the loss. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Crossing

open Inverse Sampling
variable {q p l k m n d s r a b i j K H : ℕ}

noncomputable section
variable (h : Ready p q)
include h

theorem difference (u : Point p q) :
    ‖truncated u-value u‖ ≤ 12/(2:ℝ)^(2^p) := by
  let z := rate u ^ (2^p)
  let t := 1/(2:ℝ)^(2^p)
  have hz : ‖z‖ ≤ t := by
    simpa [z,t,norm_pow,div_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (ratio_small h u) (2^p)
  have ht : t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rw [truncated,←map_pow]
  change ‖value u * ((1-z)*(1-conj z))-value u‖ ≤ _
  rw [show value u * ((1-z)*(1-conj z))-value u =
    value u * (z*conj z-z-conj z) by ring,norm_mul]
  have hb : ‖z*conj z-z-conj z‖ ≤ t+t+t := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_mul,Complex.norm_conj]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hz.trans ht)).trans hz) hz
    · rwa [Complex.norm_conj]
  exact (mul_le_mul (value_bound h u) hb (norm_nonneg _) (by norm_num)).trans_eq (by unfold t;ring)

theorem Ready.gain : 2*p+4 ≤ Crossing.gain p q := by
  have := h.room
  unfold Crossing.gain debit
  omega

theorem estimate :
    ‖(2:ℂ)^p * avg (scaled (p:=p) (q:=q)) - 2^p * (loss q:ℂ)‖ ≤ 1/2^(2^p) := by
  have hh := expectation h.even (by have := h.pos;omega) (by have := h.room;omega) h.rows
  have ha := avg_norm (fun u : Point p q => truncated u - value u)
    (12/(2:ℝ)^(2^p)) (by positivity) (difference h)
  rw [avg,sum_sub_distrib,sub_div] at ha
  change ‖avg (truncated (p:=p) (q:=q)) - avg value‖ ≤ _ at ha
  rw [scaled_avg h,←hh,←mul_sub,←sub_div,norm_mul,norm_div,norm_pow,norm_pow,
    Complex.norm_ofNat]
  have ht : (2:ℝ)^p*12 ≤ 2^gain p q := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by have := h.gain;omega : p+4 ≤ gain p q))
    rw [pow_add]
    gcongr;norm_num
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by positivity))
    (show (0:ℝ) ≤ 2^p by positivity)).trans
  field_simp
  exact ht

theorem loss_tiny : ‖(loss q:ℂ)‖ ≤ 1/2^(2*p) := by
  rw [←expectation h.even (by have := h.pos;omega) (by have := h.room;omega) h.rows,
    norm_div,norm_pow,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (avg_norm value 4 (by norm_num) (value_bound h))
    (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.gain)
  rw [pow_add,mul_comm]
  gcongr;norm_num

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
