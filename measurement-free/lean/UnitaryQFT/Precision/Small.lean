import UnitaryQFT.Circuit.Controlled
import LinearQFT.Circuit.Modular
import UnitaryQFT.Circuit.Alphabet

noncomputable section
namespace UnitaryQFT.Precision
open Matrix Finset LinearQFT LinearQFT.Circuit LinearQFT.Compiler
open scoped ComplexConjugate

/-! The small widths are genuine exceptions to a precision lower bound.
Each phase in a one-bit split has denominator at most eight. -/

open LinearQFT.Blocks

private theorem one_qubit : Gates 3 (qft 1) 1 0 := by
  apply (Gates.H.view oneBit_wire).congr
  ext i j
  have two : ∀ x : Word 1, x = 0 ∨ x = 1 := by decide
  have ht : oneBit 1 = true := by decide
  have hf : oneBit 0 = false := by decide
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
    simp [qft_apply,LinearQFT.hadamard,ht,hf,minus_one]

private theorem phase_cost {n : ℕ} (h : 1+n ≤ 3) :
    Gates 3 (diagonal (Function.uncurry (full (a:=1) (q:=n)))) (40*(1+n)) 1 := by
  let f (x : Word n) := scaled (1+n) (1+n) x.val
  have hf : f (zeros _) = 0 := by simp [f,scaled]
  have hg := ctrl_cost (projected_phase (Projection.scaledWord n (1+n) (1+n))
    hf 1 h).gate
  apply (hg.view (oneBit_wire.prod (Wiring.refl (Word n)))).congr
  ext ⟨i,x⟩ ⟨j,y⟩
  have two : ∀ x : Word 1, x = 0 ∨ x = 1 := by decide
  have ht : oneBit 1 = true := by decide
  have hz : oneBit 0 = false := by decide
  have ha (x : Word n) : full (1 : Word 1) x = χ (scaled (1+n) (1+n) x.val) := by
    rw [full,scaled,Nat.sub_self,pow_zero,one_mul,χ_nat]
    rw [show (1 : Word 1).val = 1 by decide,Nat.cast_one,one_mul]
  have hb (x : Word n) : full (0 : Word 1) x = 1 := by simp [full]
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
    simp [ctrl,branches_apply,ht,hz,Matrix.one_apply,diagonal_apply,Function.uncurry,ha,hb,
      show (0 : Word 1) ≠ 1 by decide,show (1 : Word 1) ≠ 0 by decide]

private theorem small_gates {n : ℕ} (h : n ≤ 3) : ∃ g a, Gates 3 (qft n) g a := by
  induction n with
  | zero =>
    have he : qft 0 = 1 := by
      ext x y
      have hh : ∀ x : Word 0, x = 0 := by decide
      rw [hh x,hh y]; simp [qft_apply]
    rw [he]; exact ⟨_,_,Gates.skip⟩
  | succ n ih =>
    obtain ⟨g,a,hg⟩ := ih (by omega)
    rw [Nat.add_comm n 1,exact_step]
    have hc := (hg.right (Word 1)).mul ((phase_cost (n:=n) (by omega)).mul
      (one_qubit.left (Word n)))
    exact ⟨_,_,((routed hc).wire (Wiring.out 1 n).symm (Wiring.join 1 n).symm).gates⟩

/-- At most three input qubits admit exact finite circuits for both
transforms. All temporary qubits are restored to zero. -/
theorem small_exact {n : ℕ} (h : n ≤ 3) :
    ∃ g a, Alphabet (qft n) g a ∧ Alphabet (ctrl (qft n)) g a := by
  obtain ⟨g,a,hg⟩ := small_gates h
  exact ⟨_,_, (Alphabet.of_gates hg).mono (by show 9*g ≤ 9*(40*g); omega)
    (Nat.le_succ a),Alphabet.of_gates (ctrl_cost hg)⟩

end UnitaryQFT.Precision
