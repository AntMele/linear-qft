import UnitaryQFT.Crossing.Weight
import UnitaryQFT.Crossing.Uniform

/-! The ratio in the two geometric series is zero for a direct average. For a shortened average the bound follows from the distance to the nearest integer. -/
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

def directed (neg : Bool) (d : ℕ) : ℝ := if neg then -(d:ℝ) else d

theorem directed_abs (neg : Bool) (d : ℕ) : |directed neg d| = d := by
  cases neg <;> simp [directed]

theorem root_eq (b : Word q) {neg : Bool} (hd : allowed q neg d) :
    root b (residue q neg d) = turn (((high b:ℝ)/2^(q/2) - directed neg d) / (2^q:ℕ)) := by
  have hn : d ≤ 2^q := by have := admissible hd;omega
  cases neg with
  | false => simp [root,residue,directed]
  | true =>
    simp only [root,residue,directed,if_true,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_ofNat]
    have h : turn 1 = 1 := by simpa using turn_nat 1
    have ht (x : ℝ) : turn (x-1) = turn x := by
      conv_rhs => rw [←sub_add_cancel x 1,turn_add,h,mul_one]
    rw [show ((high b:ℝ)/2^(q/2) - (2^q-d))/2^q =
        ((high b:ℝ)/2^(q/2) - -d)/2^q - 1 by field_simp;ring,ht]

def ratio (p i q : ℕ) (w : ℂ) := if i ≤ 2*p then 0 else shortMean (2^bits p i q) w
def leading (p i q : ℕ) (w : ℂ) :=
  if i ≤ 2*p then shortMean (2^q) w else Inverse.signed (2^q) (2^bits p i q) w

theorem ratio_le (even : q/2+q/2=q) (b : Word q) (hi : i < q)
    {neg : Bool} (he : 2^i ≤ d) (hd : allowed q neg d) :
    ‖ratio p i q (root b (residue q neg d))‖ ≤ 1 / (2^p:ℝ)^2 := by
  unfold ratio
  split
  · rw [norm_zero];positivity
  next hl =>
    rw [root_eq b hd]
    have hle : (2:ℝ) ≤ 2^i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ i)
    have hlow : (high b:ℝ)/2^(q/2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (high_lt even b).le
    have hhigh : |directed neg d| ≤ ((2^q:ℕ):ℝ)/2 := by
      rw [directed_abs,le_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast admissible hd
    have hlen : ((2^bits p i q:ℕ):ℝ)*2^i = ((2^q:ℕ):ℝ) * ((2^p:ℕ):ℝ)^2 := by
      push_cast;exact length hi (by omega)
    have h := shortMean_bound (M:=2^q) (P:=2^p) (H:=2^bits p i q)
      (by positivity) (by positivity) (by positivity) hlen hle (by positivity) hlow
      (by rw [directed_abs];exact_mod_cast he) hhigh
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem leading_le (p i q : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖leading p i q w‖ ≤ 1 := by
  unfold leading
  split
  · rw [shortMean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact (norm_sum_le _ _).trans_eq (by simp [hw])
  · exact signed_bound _ _ hw

theorem fraction {w : ℂ} (hi : i < q) (hr : ‖ratio p i q w‖ < 1) :
    leading p i q w / (1 - ratio p i q w) / 2^excess p i = shortMean (2^q) w := by
  by_cases hl : i ≤ 2*p
  · simp [leading,ratio,excess,hl]
  rw [leading,ratio,if_neg hl,if_neg hl]
  rw [ratio,if_neg hl] at hr
  have h := small_kernel_series (2^q) (by positivity : 0 < 2^bits p i q) hr
  have hn := h.unique ((hasSum_geometric_of_norm_lt_one hr).mul_left
    (2 * ((2^bits p i q:ℕ):ℂ) / (2^q:ℕ) * Inverse.signed (2^q) (2^bits p i q) w))
  rw [hn,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,extracted hi (by omega)]
  ring

end

end Crossing

end UnitaryQFT.Preprocessing.Wired
