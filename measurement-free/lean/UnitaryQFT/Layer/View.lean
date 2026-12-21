import UnitaryQFT.Layer.Bound

/-! Changing the interface preserves the operator error. Returning only the zero block can only reduce it. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

namespace Close

theorem view (hx : Close c X d) (v : B ≃ A) (r : Pos A ≃ Pos B)
    (hr : ∀ x i, atBit (v x) i = atBit x (r i)) :
    Close (Wired.view c r) (X.submatrix v v) d := by
  obtain ⟨U,hu,hx⟩ := hx
  have hd := (norm_nonneg _).trans hx
  exact ⟨_,hu.view v r hr,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr hx).coords v v)⟩

theorem left (hx : Close c X d) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Close (Wired.left c B) (onLeft X B) d := by
  obtain ⟨U,hu,hx⟩ := hx
  have hd := (norm_nonneg _).trans hx
  exact ⟨_,hu.left B,(operator_error_iff _ _ hd).mp
    (((operator_error_iff _ _ hd).mpr hx).onLeft hd B)⟩

theorem hide {u : Circuit (A × B)} {M : Sq (A × B)} (hx : Close u M d)
    (r : Pos B ≃ Fin b) :
    Close (Wired.hide r u) (zeroBlock (init A (zeros B)) M) d := by
  obtain ⟨U,hu,hx⟩ := hx
  let J := init A (zeros B)
  have hj : ‖J‖ ≤ 1 := iso_op_le (init_iso _)
  have he : Has (Wired.hide r u) (zeroBlock (init A (zeros B)) U) := by
    convert hu.hide r using 1
    ext x y
    rw [read_block,submatrix_apply]
  refine ⟨_,he,?_⟩
  rw [zeroBlock,zeroBlock,← Matrix.sub_mul, ← Matrix.mul_sub,Matrix.mul_assoc]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans
    ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hj).trans hx))

end Close

end Layer

end UnitaryQFT.Preprocessing.Wired
