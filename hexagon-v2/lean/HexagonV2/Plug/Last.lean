import HexagonV2.Erase.Family
import HexagonV2.Simulation.Tensor
import HexagonV2.Correction.Parameters

/-!
# The final unpaired word

A single transform can use the same subroutine as the batch. Supply
zeros on the other words and undo their uniform superpositions with
Hadamards. The entire joint error is then charged only once.
-/

noncomputable section
namespace HexagonV2.Plug
open HexagonV2.Twice HexagonV2.Checks HexagonV2.Simulation HexagonV2.Overlap
open LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {q g s : ℕ} {η : ℝ}

def split (g s : ℕ) : Word s × ListWord (Fin g) s ≃ ListWord (Fin (g+1)) s :=
  Fin.consEquiv (fun _ => Word s)

theorem split_transform (g s : ℕ) :
    (transform (Fin (g+1)) s).submatrix (split g s) (split g s) =
      qft s ⊗ₖ transform (Fin g) s := by
  ext ⟨x,u⟩ ⟨y,v⟩
  simp [split,Fin.consEquiv,transform,LinearQFT.parallel,Fin.prod_univ_succ]

def last (D : Device (ListWord (Fin (g+1)) s)) :=
  ((D.wire (split g s) (split g s)).after
    (onRight (Word s) (plusWords (Fin g) s)ᴴ)).hide 0

theorem last_correct {D : Device (ListWord (Fin (g+1)) s)}
    (h : D.implements (transform (Fin (g+1)) s) η) :
    (last D).implements (qft s) η := by
  have hh := h.wire (split g s) (split g s)
  rw [split_transform] at hh
  refine (hh.after ((adj_iso plus_iso).onRight _)).hide (qft_iso _) 0
    (tensor_init _ _ _ plus_iso _ ?_)
  intro x
  rw [wave_sum]; simp [wave]

def single (D : Device (ListWord (Fin g) s)) (hg : 0 < g) : Device (Word s) :=
  match g, D, hg with
  | _+1, D, _ => last D

theorem single_correct {D : Device (ListWord (Fin g) s)}
    (h : D.implements (transform (Fin g) s) η) (hg : 0 < g) :
    (single D hg).implements (fourier (2^s)) η := by
  rw [qubit_fourier]
  cases g with
  | zero => omega
  | succ g => exact last_correct h

end HexagonV2.Plug
