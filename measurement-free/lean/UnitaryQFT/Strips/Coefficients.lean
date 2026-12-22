import UnitaryQFT.Strips.Local
import UnitaryQFT.Recenter.Long

/-! Generate the two complex constants for every exponent in the batch. The short constant uses O(p) bits, and the long correction uses 2^p fractional bits. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Exact.Run Calibration.Recenter Fast
variable {u : Gaussian}

structure Ready (p k h b d : ℕ) : Prop where
  large : 4 ≤ p
  grid : k ≤ p
  short : 1 ≤ b
  width : b ≤ p
  small : b+10 ≤ h
  span : h ≤ 2048*p
  degree : 96*p ≤ b*d

structure Inputs where
  main : Gaussian
  correction : Gaussian

def offset (s p : ℕ) (u : Gaussian) :=
  u.sub ((Gaussian.ofInt 1).scale (centerBits s p))

def prepare (s p : ℕ) : Charged Inputs :=
  let v := compute (allocation s (128*p)) s (128*p)
  let t := long s p
  ⟨⟨offset s p v.out,t.out⟩,v.cost+t.cost+4*Fast.scan (2^allocation s (128*p))⟩

def fractional (p k h b : ℕ) := centerBits (k+h) p - (k+b)
def delay (p k : ℕ) := 96*p-k

noncomputable section

def base (p k h b : ℕ) := (prepare (k+h) p).out.main.val (fractional p k h b)

def adjustment (p k h : ℕ) := (prepare (k+h) p).out.correction.val (2^p)

def value (p k h b : ℕ) :=
  base p k h b/2^b + adjustment p k h / 2^delay p k

variable (q : Ready p k h b d)
include q

theorem lengths : fractional p k h b ≤ 2310*p ∧ 95*p ≤ delay p k := by
  have := q.grid
  have := q.large
  have := q.span
  unfold fractional delay centerBits Root.bits
  omega

theorem base_eq : base p k h b = 2^(k+b) * (z₀ (k+h) p-1) := by
  have hw : k+b ≤ centerBits (k+h) p := by
    have := q.width
    unfold centerBits Root.bits; omega
  have ha : ((Gaussian.ofInt 1).scale (centerBits (k+h) p)).val (centerBits (k+h) p) = 1 := by
    simpa [Gaussian.val_ofInt] using Gaussian.val_scale (Gaussian.ofInt 1) 0 (centerBits (k+h) p)
  have he : (prepare (k+h) p).out.main.val (centerBits (k+h) p) = z₀ (k+h) p - 1 := by
    simp only [prepare,compute_eq (enough ..),offset,Gaussian.val_sub,ha]
    rfl
  rw [←he,base,Gaussian.val,Gaussian.val,fractional]
  rw [show (2:ℂ)^centerBits (k+h) p = 2^(centerBits (k+h) p-(k+b))*2^(k+b) by
    rw [←pow_add,Nat.sub_add_cancel hw]]
  field_simp

theorem split :
    step k h = base p k h b / 2^b + Recenter.t (k+h) p / 2^delay p k := by
  have hd : delay p k+k = 96*p := by have := q.grid; unfold delay;omega
  rw [base_eq q,step,Recenter.t,Recenter.difference]
  push_cast
  rw [←pow_mul,mul_comm p 96,←hd,pow_add (2:ℂ) k b,pow_add (2:ℂ) (delay p k) k]
  field_simp
  ring

theorem base_small : ‖base p k h b‖ ≤ 1/16 := by
  have hs : 2 ≤ k+h := by have := q.small;omega
  have h₀ : ‖χ (1 : Word (k+h))-1‖ ≤ 16 / (2:ℝ)^(k+h) := by
    have hc := step_bound 0 (show 3 ≤ k+h by have := q.small;omega)
    unfold step at hc
    rw [pow_zero,one_mul,←Nat.cast_one,χ_nat,Nat.cast_one,Nat.zero_add] at hc
    rw [←Nat.cast_one,χ_nat,Nat.cast_one]
    exact hc
  have he := (norm_sub_le_norm_sub_add_norm_sub _ (χ (1 : Word (k+h))) _).trans
    (add_le_add (Root.accuracy hs (128*p)) h₀)
  rw [base_eq q,norm_mul,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [mul_add,←mul_div_assoc,←mul_div_assoc]
  have hw : k+b+10 ≤ 128*p := by have := q.grid;have := q.width;have := q.large;omega
  have hq : k+b+10 ≤ k+h := by have := q.small;omega
  refine (add_le_add (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw))
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq))).trans ?_
  rw [pow_add _ (k+b)]
  field_simp; norm_num

theorem adjustment_small : ‖adjustment p k h‖ ≤ 1/4 :=
  long_small (by have := q.small;omega) q.large

theorem value_error : ‖step k h - value p k h b‖ ≤ 3 / (2:ℝ)^(2^p) := by
  rw [split q,value,add_sub_add_left_eq_sub,←sub_div,norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans
    (long_error (by have := q.small;omega) _)

end

end Strips

end UnitaryQFT.Preprocessing.Wired
