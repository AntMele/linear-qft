import HexagonV2.Physical.Approx
import HexagonV2.Simulation.Tensor

/-!
# Restricting a circuit to initialized wires
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation
variable {η ε : ℝ} {M : Sq (A × B)}

theorem Approx.hide (h : Approx M g d η) (hu : IsIso U)
    (he : M * init A (zeros B) = init A (zeros B) * U) :
    Approx U (g+width B) d η := by
  obtain ⟨D,⟨r,hz,hw,k⟩,hD⟩ := h
  exact ⟨_,realized_matrix (by rw [zeros_prod,hz])
    (by rw [width_prod]; omega)
    (k.regroup.mono (Nat.le_add_right _ _) le_rfl),
    hD.hide hu (zeros B) he⟩

theorem Approx.tensor {T : Sq B} (hU : Approx U g d η) (hT : Approx T h t ε) :
    Approx (U ⊗ₖ T) (g+h) (d+t) (η+ε) := by
  rw [← tensor_mul]
  exact (hU.left B).seq (hT.right A)

theorem Approx.move {e : A ≃ A} (h : Moves e g d) : Approx (perm e) g d 0 :=
  Approx.of_builds h.builds (perm_iso _)

theorem Approx.after (hu : Approx U g d η) (hv : Builds V h t) (hV : IsIso V) :
    Approx (V * U) (g+h) (d+t) η :=
  (hu.seq (Approx.of_builds hv hV)).mono le_rfl le_rfl (by simp)

theorem Approx.before (hu : Approx U g d η) (hv : Builds V h t) (hV : IsIso V) :
    Approx (U * V) (h+g) (t+d) η :=
  ((Approx.of_builds hv hV).seq hu).mono le_rfl le_rfl (by simp)

end HexagonV2.Physical
