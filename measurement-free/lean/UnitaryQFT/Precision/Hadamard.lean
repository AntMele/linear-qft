import UnitaryQFT.Precision.Score

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler UnitaryQFT.Preprocessing
open scoped ComplexConjugate

/-! Propagating a Pauli string across a marked Hadamard. Pairing
each basis string with its translate makes the calculation two-dimensional. -/

variable {n : ℕ}

def shiftMask (i : Fin n) (b : Bool) (f : Bits n) :=
  if f i = b then f else toggle i f

def shiftSign (i : Fin n) (b : Bool) (f : Bits n) (z : Bits n → Bool) :=
  if f i = b then z else markZ z i

theorem Good.shift {z : Bits n → Bool} (h : Good z) (i : Fin n) (b : Bool) (f : Bits n) :
    Good (shiftSign i b f z) := by
  unfold shiftSign; split
  · exact h
  · exact h.mark _

private theorem pair (a b c : Bool) (v w x y : ℂ) :
    ((sg (a ^^ c)*v + w)/rt) * ((sg c*x + y)/rt) +
      ((-sg (a ^^ c)*w + v)/rt) * ((-sg c*y+x)/rt) * sg b =
    sg (a && b) * (if a = b then v*x + sg b*w*y else sg c*(w*x - sg b*v*y)) := by
  simp only [div_mul_div_comm, ←sq,rt_sq]
  cases a <;> cases b <;> cases c <;> norm_num [sg] <;> ring

private theorem mix_toggle_left (i : Fin n) (f x : Bits n) :
    mix (toggle i f) x = toggle i (mix f x) := by
  funext j; by_cases h : j = i
  · subst j; simp
  · simp [h]

private theorem paired {i : Fin n} {d : Finset (Fin n)} (h : i ∉ d)
    (s : Bool) (ψ : Ket (Bits n)) (f : Bits n) (z : Bits n → Bool)
    (b : Bool) (hb : ∀ x, z (toggle i x) = (b ^^ z x)) (x : Bits n) :
    let term := fun (v : Ket (Bits n)) (a : Bits n) (q : Bits n → Bool) (y : Bits n) =>
      conj (v (mix a y)) * v y * sg (q y) * pending s d y
    term (hstep i ψ) f z x + term (hstep i ψ) f z (toggle i x) =
      sg (f i && b) * (term ψ (shiftMask i b f) (shiftSign i b f z) x +
        term ψ (shiftMask i b f) (shiftSign i b f z) (toggle i x)) := by
  dsimp only
  have he := pair (f i) b (x i) (conj (ψ (mix f x))) (conj (ψ (toggle i (mix f x))))
    (ψ x) (ψ (toggle i x))
  simp only [hstep,mix_toggle,toggle_twice i _,toggle_self,mix_apply,sg_not,map_div₀,
    map_add,map_mul,conj_sg,conj_rt,hb,sg_xor b,pending_toggle h]
  unfold shiftMask shiftSign
  by_cases e : f i = b
  · rw [if_pos e] at he
    rw [if_pos e,if_pos e,hb,sg_xor b]
    rw [show (f i ^^ !x i) = !(f i ^^ x i) by simp,sg_not]
    linear_combination (sg (z x) * pending s d x) * he
  · rw [if_neg e] at he
    simp only [if_neg e,markZ,mix_toggle_left,toggle_twice i _,hb,
      toggle_self,sg_xor,sg_not] at *
    linear_combination (sg (z x) * pending s d x) * he

private theorem paired_sum (i : Fin n) (F : Bits n → ℂ) :
    ∑ x, (F x + F (toggle i x)) = 2*∑ x, F x := by
  rw [Finset.sum_add_distrib,two_mul]
  congr 1
  exact Fintype.sum_equiv ((toggle_twice i).toPerm _) _ _ (fun _ => rfl)

theorem score_hadamard {i : Fin n} {d : Finset (Fin n)} (h : i ∉ d)
    (s : Bool) (ψ : Ket (Bits n)) (f : Bits n) (z : Bits n → Bool)
    (b : Bool) (hb : ∀ x, z (toggle i x) = (b ^^ z x)) :
    score s (evolve s ψ (.H i)) f z d =
    sg (f i && b) * score s ψ (shiftMask i b f) (shiftSign i b f z) d := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_left_comm (2:ℂ) (sg _)]
  unfold score
  rw [← paired_sum i,← paired_sum i,Finset.mul_sum]
  exact sum_congr rfl fun x _ => paired h s ψ f z b hb x

end UnitaryQFT.Precision
