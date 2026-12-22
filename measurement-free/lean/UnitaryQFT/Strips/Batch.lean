import UnitaryQFT.Strips.Row

/-! Dropping the terms with total exponent greater than 3P introduces error at most two times 2⁻ᴾ, uniformly over all input pairs. -/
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

open Digits
noncomputable section

abbrev ListOf (m p k : ℕ) := Fin m → Row p k

def total (b : ℕ) (u : ListOf m p k) := ∑ i, length b (u i)

def amplitude (h b d : ℕ) (f : Fin m → ℕ) (u : ListOf m p k) :=
  ∏ i, part h b d (f i) (u i)

def clipped (p k h b d : ℕ) (f : Fin m → ℕ) :=
  ∑ u : ListOf m p k, if total b u ≤ 3*2^p then amplitude h b d f u else 0

def ideal (k h : ℕ) (f : Fin m → ℕ) :=
  ∏ i, χ (f i:Word (k+h))

theorem modest {x : ℝ} (hx : 0 ≤ x) (h : m*x ≤ 1/2) : (1+x)^m ≤ 1+2*(m*x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    rw [Nat.cast_succ] at h
    have hh : m*x ≤ 1/2 := by linarith
    refine (mul_le_mul_of_nonneg_right (ih hh) (by linarith : 0 ≤ 1+x)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hh hx]

variable {f : Fin m → ℕ} (q : Ready p k h b d)
include q

theorem batch_room (hm : m ≤ 2^p) :
    (1+16/(2:ℝ)^(28*p))^m ≤ 2 := by
  have hh : (m:ℝ)* (16/(2:ℝ)^(28*p)) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ = (m:ℝ)*2^5 := by ring
      _ ≤ 2^p * 2^5 := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by have := q.large;omega)
  exact (modest (by positivity) hh).trans (by linarith)

theorem batch_norm (hm : m ≤ 2^p) (hf : ∀ i, f i ≤ 2^k) :
    ∑ u : ListOf m p k, ‖amplitude h b d f u‖*rate^total b u ≤ 2 := by
  have hr := rate_ge
  have hh : (∏ i, billSum p k h b d (f i)) ≤ ∏ _ : Fin m, (1+16/(2:ℝ)^(28*p)) :=
    prod_le_prod (fun i _ => sum_nonneg fun _ _ => by positivity) (fun i _ => row_norm q (hf i))
  rw [prod_const,card_univ,Fintype.card_fin] at hh
  refine le_trans ?_ (hh.trans (batch_room q hm))
  unfold billSum
  rw [Fintype.prod_sum]
  exact le_of_eq (sum_congr rfl fun u _ => by
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,amplitude,norm_prod]; rfl)

theorem batch_sum (hf : ∀ i, f i ≤ 2^k) :
    ∑ u : ListOf m p k, amplitude h b d f u = ∏ i, target p k h b (f i) := by
  rw [show (fun i => target p k h b (f i)) =
    fun i => ∑ y : Row p k, part h b d (f i) y from funext (fun i => (part_sum q (hf i)).symm)]
  exact (Fintype.prod_sum _).symm

theorem discarded (hm : m ≤ 2^p) (hf : ∀ i, f i ≤ 2^k) :
    ‖clipped p k h b d f - ∏ i, target p k h b (f i)‖ ≤ 2/(2:ℝ)^(2^p) := by
  rw [←batch_sum q hf,clipped,←sum_sub_distrib,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ (2:ℝ)^(2^p))).trans ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) (batch_norm q hm hf)
  intro u _
  have := rate_ge
  split
  · rw [sub_self,norm_zero,zero_mul];positivity
  · next ht =>
    rw [zero_sub,norm_neg]
    exact mul_le_mul_of_nonneg_left ((rate_bound _).trans
      (pow_le_pow_right₀ rate_ge (le_of_not_ge ht))) (norm_nonneg _)

end

end Strips

end UnitaryQFT.Preprocessing.Wired
