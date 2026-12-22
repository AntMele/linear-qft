import UnitaryQFT.Precision.Wires

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! During backwards propagation, d records the unpaired T gates on
the wires flipped by f. A second T on the same interval clears the entry. -/

variable {n : ℕ}

def root (s : Bool) : ℂ := if s then -rt else rt
def oddPhase (s b : Bool) : ℂ := (1 - Complex.I * sg b) / root s

theorem root_ne (s : Bool) : root s ≠ 0 := by
  cases s <;> simp [root]
theorem root_sq (s : Bool) : root s ^ 2 = 2 := by
  cases s <;> simp [root,rt_sq]

private theorem eighth : χ (1 : Word 3) = (1 + Complex.I)/rt := by
  have he : χ (1 : Word 3) = Complex.exp (((Real.pi/4:ℝ):ℂ)*Complex.I) := by
    rw [χ_turn,turn,phase,show (1 : Word 3).val = 1 by decide]
    push_cast; ring_nf
  rw [he,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,
    Real.sin_pi_div_four,Real.cos_pi_div_four]
  push_cast
  change rt / 2 + rt / 2 * Complex.I = _
  rw [eq_div_iff rt_ne]
  linear_combination ((1+Complex.I)/2) * rt_sq

@[simp] theorem conj_rt : conj rt = rt := Complex.conj_ofReal _

theorem T_off (s b : Bool) : conj (phaseT s b) * phaseT s b = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  cases b <;> simp [phaseT]

theorem T_on (s b : Bool) : conj (phaseT s (!b)) * phaseT s b = oddPhase s b := by
  cases s <;> cases b <;> simp [phaseT,oddPhase,root,eighth,sub_eq_add_neg] <;> ring

theorem oddPhase_sq (s b : Bool) : oddPhase s b ^ 2 = -Complex.I * sg b := by
  rw [oddPhase,div_pow,root_sq,div_eq_iff (by norm_num : (2:ℂ) ≠ 0)]
  cases b <;> simp only [sg_false,sg_true] <;> linear_combination Complex.I_sq

def pending (s : Bool) (d : Finset (Fin n)) (x : Bits n) : ℂ :=
  ∏ i ∈ d, oddPhase s (x i)

theorem pending_insert {i : Fin n} {d : Finset (Fin n)} (h : i ∉ d) (s : Bool) (x : Bits n) :
    pending s (insert i d) x = oddPhase s (x i) * pending s d x :=
  prod_insert h

theorem pending_toggle {i : Fin n} {d : Finset (Fin n)} (h : i ∉ d) (s : Bool) (x : Bits n) :
    pending s d (toggle i x) = pending s d x := by
  apply prod_congr rfl
  intro j hj
  rw [toggle_other (show j ≠ i by rintro rfl; contradiction)]

def markZ (z : Bits n → Bool) (i : Fin n) : Bits n → Bool := fun x => z x ^^ x i

theorem Good.mark {z : Bits n → Bool} (h : Good z) (i : Fin n) : Good (markZ z i) :=
  h.xor (good_bit i)

def score (s : Bool) (ψ : Ket (Bits n)) (f : Bits n) (z : Bits n → Bool)
    (d : Finset (Fin n)) : ℂ :=
  ∑ x : Bits n, conj (ψ (mix f x)) * ψ x * sg (z x) * pending s d x

variable (s : Bool) (ψ : Ket (Bits n)) (f : Bits n) (z : Bits n → Bool)
  {d : Finset (Fin n)} {i j : Fin n}

theorem expand_pending (h : i ∉ d) :
    score s ψ f z (insert i d) =
      (score s ψ f z d - Complex.I * score s ψ f (markZ z i) d)/root s := by
  simp only [score,pending_insert h,markZ,sg_xor,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  rw [oddPhase]
  ring

theorem score_off (hf : f i = false) :
    score s (evolve s ψ (.T i)) f z d = score s ψ f z d := by
  unfold score
  apply sum_congr rfl
  intro x _
  simp only [evolve,mix_apply,hf,Bool.false_xor,map_mul]
  linear_combination (conj (ψ (mix f x)) * ψ x * sg (z x) * pending s d x) * T_off s (x i)

theorem score_start (hf : f i = true) (h : i ∉ d) :
    score s (evolve s ψ (.T i)) f z d = score s ψ f z (insert i d) := by
  unfold score
  apply sum_congr rfl
  intro x _
  simp only [evolve,mix_apply,hf,Bool.true_xor,map_mul,pending_insert h]
  linear_combination (conj (ψ (mix f x)) * ψ x * sg (z x) * pending s d x) * T_on s (x i)

theorem score_pair (hf : f i = true) (h : i ∉ d) :
    score s (evolve s ψ (.T i)) f z (insert i d) =
      -(Complex.I * score s ψ f (markZ z i) d) := by
  simp only [score,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  simp only [evolve,mix_apply,hf,Bool.true_xor,map_mul,pending_insert h,markZ,sg_xor]
  linear_combination
    (conj (ψ (mix f x)) * ψ x * sg (z x) * pending s d x * oddPhase s (x i)) * T_on s (x i) +
    (conj (ψ (mix f x)) * ψ x * sg (z x) * pending s d x) * oddPhase_sq s (x i)

theorem score_cnot (h : i ≠ j) (hj : j ∉ d) :
    score s (evolve s ψ (.CNOT i j h)) f z d =
    score s ψ (cnot i j f) (z ∘ cnot i j) d := by
  apply Fintype.sum_equiv ((cnot_twice h).toPerm _)
  intro x
  have hp : pending s d (cnot i j x) = pending s d x := by
    apply prod_congr rfl
    intro k hk
    rw [cnot,Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)]
  change conj (ψ (cnot i j (mix f x))) * ψ (cnot i j x) * sg (z x) * pending s d x =
    _ * _ * sg (z (cnot i j (cnot i j x))) * pending s d (cnot i j x)
  rw [hp,cnot_twice h x,cnot_mix]
  rfl

end UnitaryQFT.Precision
