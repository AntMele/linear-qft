import UnitaryQFT.Synthesis.Block
import LinearQFT.Circuit.Projection

/-!
Copy a list of specified bits, apply a circuit on that list and undo the
copy. In the zero block this reads only the diagonal entries of the
supplied matrix. No assumption that its errors are diagonal is required.
-/

noncomputable section
namespace UnitaryQFT.Shifts
open LinearQFT LinearQFT.Circuit Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [DecidableEq A]

def pull (f : A → B) (U : Sq B) : Sq A := diagonal (fun x => U (f x) (f x))

theorem pull_smul (f : A → B) (c : ℂ) (U : Sq B) :
    pull f (c • U) = c • pull f U := by
  ext i j
  simp [pull, diagonal_apply, mul_ite]

variable [Fintype A] [Fintype B] [DecidableEq B]

theorem pull_error (f : A → B) (U V : Sq B) : ‖pull f U - pull f V‖ ≤ ‖U - V‖ := by
  apply (operator_error_iff _ _ (norm_nonneg _)).mp
  apply diagonal_near (norm_nonneg _)
  intro x
  let v := (U - V) *ᵥ basis (f x)
  have he : ‖v (f x)‖ ≤ len v := by
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hv := (op_norm_iff (U - V) (norm_nonneg _)).mpr le_rfl (basis (f x))
  rw [len_basis, mul_one] at hv
  simpa only [v, mul_basis, Matrix.sub_apply] using he.trans hv

variable [Reg A] [Reg B] {g : ℕ}

private def copier (f : A → B) (z : A × B) : A × B :=
  (z.1, xorSubset univ z.2 (f z.1))

private theorem copier_cost {f : A → B} (h : Projection f) :
    Gates 3 (move (copier f)) (width B) 0 :=
  (copy_subset (P := 3) h univ).gate

omit [Reg A] in
private theorem undo_copy (f : A → B) (U : Sq B) :
    zeroBlock (init A (zeros B)) ((move (copier f))ᴴ * onRight A U * move (copier f)) =
      pull f U := by
  ext x y
  rw [read_block, move_col, ← conjTranspose_conjTranspose (onRight A U),
    ← conjTranspose_mul, conjTranspose_apply, move_col, conjTranspose_apply,
    star_star, copier, copier, xorSubset_zero, xorSubset_zero, onRight_apply]
  by_cases he : x = y <;> simp [pull, he]

/-- At most one gate per target bit in each direction and one extra register. -/
theorem pull_compiles {f : A → B} {U : Sq B} (h : Projection f) (hu : Compiles U g) :
    Compiles (pull f U) (g + 3 * width B) := by
  have hc : Compiles (move (copier f)) (width B) := by
    simpa using Compiles.of_gate (copier_cost h)
  have hr : Compiles (onRight A U) g := (hu.left A).view (Wiring.comm _ _)
  rw [← undo_copy]
  exact ((hc.adjoint.mul hr).mul hc).hide.mono (by omega)

end UnitaryQFT.Shifts
