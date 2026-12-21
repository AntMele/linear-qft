import UnitaryQFT.Product.Criterion
import UnitaryQFT.Product.Schoolbook

/-! Amplifying a phase gradient by autocorrelation. Each step uses
two copies of the smaller circuit. Averaging over translations makes
the linear term in the error independent of the input. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open Matrix LinearQFT LinearQFT.Circuit Finset Encoding Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {m n g : ℕ}

def high (n : ℕ) (x : Word m) : Word n := ↑(x.val / 2^(m-n))

theorem high_bits (h : n ≤ m) : Projection (high (m:=m) n) := by
  intro j
  change Fin n at j
  refine .inr ⟨(⟨m-n+j.val, by omega⟩ : Fin m), fun x => ?_⟩
  rw [at_word, at_word, high, bit_cast _ j.isLt, Nat.testBit_div_two_pow]
  simp [bit, Nat.add_comm]

theorem high_error (h : n ≤ m) (x : Word m) :
    ‖χ (high n x) - χ x‖ ≤ 8 / (2:ℝ)^n := by
  let r := x.val % 2^(m-n)
  have he : x = (r : Word m) + scaled m n (x.val / 2^(m-n)) := by
    simpa [r,scaled] using congrArg (fun t : ℕ => (t : Word m))
      (Nat.mod_add_div x.val (2^(m-n))).symm
  have hh : χ x = χ (r : Word m) * χ (high n x) := by
    conv_lhs => rw [he, χ_add, χ_scaled h]
    rfl
  rw [hh, ← one_sub_mul, norm_mul, norm_χ, mul_one, norm_sub_rev, χ_nat]
  refine (turn_small _).trans ?_
  have hr : (r:ℝ) ≤ 2^(m-n) := by exact_mod_cast (Nat.mod_lt x.val (by positivity : 0 < 2^(m-n))).le
  rw [abs_of_nonneg (by positivity),show (2:ℝ)^m = 2^(m-n)*2^n by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp
  nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left hr Real.pi_pos.le]

def mean (f : Word n → ℂ) := (∑ i, f i) / (2:ℂ)^n

def corr (f : Word n → ℂ) (x : Word n) :=
  mean fun i => f (x+i) * conj (f i)

theorem mean_const (a : ℂ) : mean (fun _ : Word n => a) = a := by
  simp [mean,Word,ZMod.card]

theorem mean_diff {f g : Word n → ℂ} {e : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ e) :
    ‖mean f - mean g‖ ≤ e := by
  unfold mean
  rw [← sub_div, ← sum_sub_distrib,norm_div,norm_pow,Complex.norm_ofNat,
    div_le_iff₀ (by positivity)]
  simpa [Word,ZMod.card,mul_comm] using Batch.norm_sum_bound univ (fun i => f i - g i)
    (δ := e) (fun i _ => h i)

set_option maxHeartbeats 600000 in
theorem corr_circuit (h : n ≤ m) {f : Word n → ℂ} (hf : Compiles (diagonal f) g) :
    Compiles (diagonal (corr (fun x : Word m => f (high n x)))) (2*g+400*(m+1)) := by
  have ha : Computes (fun x : Word m × Word m => high n (x.1+x.2)) (addBudget m) :=
    (sum_words Projection.fst Projection.snd).map (high_bits h)
  have hb : Computes (fun x : Word m × Word m => high n x.2) 0 :=
    .proj ((high_bits h).comp Projection.snd)
  have hc := (Product.computed_pull ha hf).mul (Product.computed_pull hb hf).adjoint
  simp only [pull,diagonal_apply_eq,diagonal_conjTranspose,Pi.star_apply,diagonal_mul_diagonal,width_word] at hc
  exact (Product.fair_average hc).mono (by unfold addBudget; omega)

end UnitaryQFT.Arithmetic
