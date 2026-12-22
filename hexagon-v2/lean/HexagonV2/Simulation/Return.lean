import HexagonV2.Simulation.Joint

/-!
# Transferring a zero-block bound

After an approximate subroutine returns, project both its workspace
and the rest of the circuit onto their initial values. This projection
cannot increase the joint error.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {w : W} {U : Sq (A × W)} {F : Sq A}

theorem compressed_approx {J : Op B A} (hJ : IsIso J) (h : Sim w U F η) :
    ‖zeroBlock (init A w * J) U - zeroBlock J F‖ ≤ η := by
  let D := init A w * J
  have he : zeroBlock (init A w * J) U - zeroBlock J F =
      Dᴴ * ((U * init A w - init A w * F) * J) := by
    unfold D
    rw [Matrix.sub_mul,Matrix.mul_sub,conjTranspose_mul,zeroBlock,zeroBlock,conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Jᴴ (init A w)ᴴ (init A w),(init_iso w).gram,Matrix.mul_one]
  rw [he]
  have hi := iso_op_le ((init_iso w).mul hJ)
  have he' := (operator_error_iff _ _ h.nonneg).mp h.error
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans ((l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (iso_op_le hJ)).trans he'))

def regroup (U : Sq ((A × B) × W)) := Twice.reorder (Equiv.prodAssoc A B W).symm U

theorem regroup_iso {U : Sq ((A × B) × W)} (hu : IsIso U) : IsIso (regroup U) :=
  reorder_iso _ hu

theorem regroup_block (U : Sq ((A × B) × W)) (b : B) (w : W) :
    zeroBlock (init A (b,w)) (regroup U) =
      zeroBlock (init (A × B) w * init A b) U := by
  have h : zeroBlock (init (A × B) w * init A b) U =
      zeroBlock (init A b) (zeroBlock (init (A × B) w) U) := by
    simp only [zeroBlock,conjTranspose_mul,Matrix.mul_assoc]
  rw [h]
  ext i j
  rw [Taylor.init_entry,Taylor.init_entry,Taylor.init_entry,regroup,reorder_entry]; rfl

theorem Sim.block {U : Sq ((A × B) × W)} {F : Sq (A × B)}
    (h : Sim w U F η) (b : B) :
    ‖zeroBlock (init A (b,w)) (regroup U) - zeroBlock (init A b) F‖ ≤ η := by
  rw [regroup_block]
  exact compressed_approx (init_iso _) h

end HexagonV2.Simulation
