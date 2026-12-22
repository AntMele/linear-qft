import HexagonV2.Simulation.Wires

/-!
# Two disjoint transforms

Both subroutines may leave small errors on their work registers. A
tensor product costs the sum of those errors.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

open scoped Kronecker

theorem tensor_mul (F : Sq A) (G : Sq B) :
    onRight A G * onLeft F B = F ⊗ₖ G := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,onRight_apply,onLeft_apply,
    mul_ite,mul_comm]

def Device.tensor (D : Device A) (E : Device B) :=
  (D.left B).seq (E.right A)

theorem Device.implements.tensor {D : Device A} {E : Device B} {F : Sq A} {G : Sq B}
    {d e : ℝ} (h : D.implements F d) (k : E.implements G e) :
    (D.tensor E).implements (F ⊗ₖ G) (d+e) := by
  rw [← tensor_mul]
  exact Device.seq_correct (h.left B) (k.right A)

theorem tensor_init (F : Sq A) (G H : Sq B) (h : IsIso H) (b : B)
    (he : ∀ i, G i b = H i b) :
    (onRight A Hᴴ * (F ⊗ₖ G)) * init A b = init A b * F := by
  rw [← tensor_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (onLeft F B),extend_init,
    ← Matrix.mul_assoc]
  have hw : onRight A G * init A b = onRight A H * init A b := by
    ext ⟨x,i⟩ y
    rw [mul_init,mul_init,onRight_apply,onRight_apply,he]
  rw [Matrix.mul_assoc (onRight A Hᴴ) (onRight A G),hw,← Matrix.mul_assoc (onRight A Hᴴ)]
  have k : onRight A Hᴴ = (onRight A H)ᴴ := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases e : x = y <;> simp [onRight_apply,e,Ne.symm]
  rw [k,(h.onRight A).gram,Matrix.one_mul]

end HexagonV2.Simulation
