import UnitaryQFT.Precision.Propagation
import UnitaryQFT.Precision.Norm

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! We test a single output bit with X + (√2 − 1)Y. In the conjugate
evaluation its Y coefficient is −√2 − 1. -/

variable {n : ℕ}

def weight (s b : Bool) : ℂ := 1 + (root s - 1) * (Complex.I * sg b)
def energy (s : Bool) := if s then D' else D
def coeff (b : Bool) : ℂ := weight false b / (Real.sqrt D : ℂ)

theorem weight_sq (s b : Bool) : ‖weight s b‖^2 = energy s := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  cases s <;> cases b <;>
    simp [weight,energy,root,rt,←D_eval,←D'_eval,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem coeff_norm (b : Bool) : ‖coeff b‖ = 1 := by
  rw [coeff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr D_pos),
    div_eq_iff (Real.sqrt_pos.mpr D_pos).ne',one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    ((weight_sq false b).trans (Real.sq_sqrt D_pos.le).symm)

def value (s : Bool) (ψ : Ket (Bits n)) (i : Fin n) : ℂ :=
  ∑ x, conj (ψ (toggle i x)) * ψ x * weight s (x i)

theorem value_form (s : Bool) (ψ : Ket (Bits n)) (i : Fin n) :
    value s ψ i = score s ψ (pin i) (fun _ => false) ∅ +
      (root s - 1) * (Complex.I * score s ψ (pin i) (fun x => x i) ∅) := by
  simp only [value,score,toggle,sg_false,pending,prod_empty,mul_one,
    Finset.mul_sum,←Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [weight]; ring

theorem value_sq (s : Bool) (ψ : Ket (Bits n)) (i : Fin n) (hψ : len ψ = 1) :
    (value s ψ i).re^2 ≤ energy s := by
  let v : Ket (Bits n) := fun x => ψ (toggle i x)
  let w : Ket (Bits n) := fun x => ψ x * weight s (x i)
  have hv : len v = 1 := (len_reindex ((toggle_twice i).toPerm _) ψ).trans hψ
  have hw : len w ^ 2 = energy s := by
    rw [len_sq]
    simp only [w,norm_mul,mul_pow,weight_sq,← Finset.sum_mul,←len_sq,hψ,one_pow,one_mul]
  have he : value s ψ i = star v ⬝ᵥ w := by
    simp [value,v,w,dotProduct,mul_assoc]
  have hb : |(value s ψ i).re| ≤ len w := by
    rw [he]; simpa only [hv,one_mul] using (Complex.abs_re_le_norm _).trans (cauchy v w)
  simpa only [sq_abs,hw] using pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem scaled_value (l : List (Gate n)) (x : Bits n) (i : Fin n) :
    Scaled (budget l ∅ {i}) (value false (state false l x) i)
      (value true (state true l x) i) := by
  have hv : Valid (pin i) ∅ {i} := by
    constructor
    · simp
    · simp [pin]
  have a := propagate l x _ _ _ _ good_zero hv
  have b := (propagate l x _ _ _ _ (good_bit i) hv).imag
  rw [value_form,value_form,root,root]
  simp only [Bool.false_eq_true,if_false,if_true,sub_mul,one_mul]
  exact a.add (b.root.sub b)

/-- A bound for the actual gate list on any basis input, without any
assumption about the state on the remaining output wires. -/
theorem list_gap (l : List (Gate n)) (x : Bits n) (i : Fin n) :
    (2:ℝ)^(wires l).card ≤ 2^(l.length+6) * risk (value false (run l *ᵥ basis x) i).re := by
  let k := budget l ∅ {i}
  have h := norm_gap (scaled_value l x i)
    (value_sq _ _ _ (state_len _ _ _)) (value_sq _ _ _ (state_len _ _ _))
  rw [←state_eq]
  let q := risk (value false (state false l x) i).re
  have hq : 0 ≤ q := by
    by_contra! hq
    exact (not_lt_of_ge h) ((mul_neg_of_pos_of_neg (by positivity) hq).trans (by norm_num))
  calc
    _ ≤ (2:ℝ)^(wires l).card * (32*4^k*q) := le_mul_of_one_le_right (by positivity) h
    _ = 2^(2*k+(wires l).card+5) * q := by
      rw [pow_add,pow_add,pow_mul]; norm_num; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hq
      have hk := budget_bound l i
      exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)

end UnitaryQFT.Precision
