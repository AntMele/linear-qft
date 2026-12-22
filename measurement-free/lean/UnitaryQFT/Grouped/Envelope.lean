import UnitaryQFT.BitPairs.Bound
import UnitaryQFT.Strips.Batch
import UnitaryQFT.Series.Polynomial
import UnitaryQFT.Quotients.Generate

/-! Weighting a term of total degree k by 2^(64 p k) still leaves an absolutely bounded sum. This estimate pays for cutting off the total degree. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Grouped

open Multiplicity
variable {p g k m K j : ℕ}


noncomputable section

def weight (z : Fin g → ℂ) (x : ListOf g p) :=
  ∏ i, z i ^ values x i

def Small (p : ℕ) (z : Fin g → ℂ) : Prop :=
  ∀ i, 2^(64*p) * ‖z i‖ ≤ 1/(2:ℝ)^(28*p)

def extra (p : ℕ) : ℝ := 16/(2:ℝ)^(28*p)

theorem half (hp : 2 ≤ p) : 1/(2:ℝ)^(28*p) ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 28*p by omega))

theorem room (hp : 2 ≤ p) (hg : g ≤ 2^p) : (1 + extra p)^g ≤ 2 := by
  have hh : (g:ℝ)*extra p ≤ 1/2 := by
    rw [extra,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    calc
      _ = (g:ℝ)*2^5 := by ring
      _ ≤ 2^p * 2^5 := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (Strips.modest (by unfold extra;positivity) hh).trans (by linarith)

theorem geometric (hp : 2 ≤ p) {b : ℝ} (hb : 0 ≤ b) (h : b ≤ 1/(2:ℝ)^(28*p)) :
    ∑ i : Word p, b ^ i.val ≤ 1 + extra p := by
  rw [Series.Parts.word_sum (fun i => b^i)]
  suffices ∀ n : ℕ, (∑ i ∈ range n, b^i) ≤ 1+2*b by
    apply (this _).trans
    unfold extra
    rw [one_div] at h
    rw [div_eq_mul_inv]
    linarith [show 0 ≤ ((2:ℝ)^(28*p))⁻¹ by positivity]
  have h' := h.trans (half hp)
  intro n
  induction n with
  | zero => simp;linarith
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,←sum_mul,pow_zero]
    nlinarith [mul_le_mul_of_nonneg_right ih hb]

theorem envelope (hp : 2 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ∑ x : ListOf g p, ‖weight z x‖ * (2:ℝ)^(64*p*degree x) ≤ 2 := by
  have hh : (∏ i, ∑ j : Word p, (2^(64*p)*‖z i‖)^j.val) ≤
      ∏ _ : Fin g, (1+extra p) :=
    prod_le_prod (fun i _ => sum_nonneg fun _ _ => by positivity)
      (fun i _ => geometric hp (by positivity) (h i))
  rw [prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum] at hh
  refine le_trans ?_ (hh.trans (room hp hg))
  exact le_of_eq (sum_congr rfl fun x _ => by
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,weight,degree,values,norm_prod,
      norm_pow,←pow_mul]
    rw [mul_comm,mul_sum])

theorem total (hp : 2 ≤ p) (hg : g ≤ 2^p) {z : Fin g → ℂ} (h : Small p z) :
    ∑ x : ListOf g p, ‖weight z x‖ ≤ 2 := by
  refine le_trans (sum_le_sum fun x _ => ?_) (envelope hp hg h)
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))

end

end Grouped

end UnitaryQFT.Preprocessing.Wired
