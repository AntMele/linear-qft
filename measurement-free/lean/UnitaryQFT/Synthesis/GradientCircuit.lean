import UnitaryQFT.Synthesis.Approx
import UnitaryQFT.Synthesis.ScalarRotation

/-! Exact circuit identities in the presence of a fixed gradient state.
We charge for preparing and removing that state only after composing
the circuits for all bit positions. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Matrix Scalar

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {w g h b : ℕ} {U V : Sq A}

def WithGradient (w : ℕ) (U : Sq A) (g : ℕ) :=
  ∃ W : Sq (A × Word w), Gates 3 W g g ∧
    W * appendKet A (gradientState w) = appendKet A (gradientState w) * U

namespace WithGradient

omit [Reg A] in
theorem entries {W : Sq (A × Word w)} :
    W * appendKet A (gradientState w) = appendKet A (gradientState w) * U ↔
      ∀ x t y, (∑ z, W (x,t) (y,z) * gradientState w z) = gradientState w t * U x y := by
  rw [← Matrix.ext_iff]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, appendKet, mul_ite, ite_mul]

theorem plain (hu : Gates 3 U g b) (hb : b ≤ g) (w : ℕ) : WithGradient w U g := by
  refine ⟨_,(hu.left _).mono le_rfl hb,entries.mpr ?_⟩
  intro x t y
  simp [onLeft_apply,ite_mul,mul_comm]

theorem mono (hu : WithGradient w U g) (hle : g ≤ h) : WithGradient w U h := by
  obtain ⟨W,hW,he⟩ := hu
  exact ⟨W,hW.mono hle hle,he⟩

theorem mul (hu : WithGradient w U g) (hv : WithGradient w V h) :
    WithGradient w (U*V) (g+h) := by
  obtain ⟨W,hW,he⟩ := hu
  obtain ⟨Z,hZ,hz⟩ := hv
  refine ⟨_,(hW.mul hZ).mono le_rfl (by omega),?_⟩
  rw [Matrix.mul_assoc,hz,← Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem right (hu : WithGradient w U g) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    WithGradient w (onRight B U) g := by
  obtain ⟨W,hW,he⟩ := hu
  refine ⟨_,(hW.right B).view (Wiring.assoc B A _),entries.mpr ?_⟩
  rintro ⟨b,x⟩ t ⟨c,y⟩
  by_cases h : b = c <;> simp [onRight_apply,h,entries.mp he]

theorem view (hu : WithGradient w U g) {e : B ≃ A} (he : Wiring e) :
    WithGradient w (U.submatrix e e) g := by
  obtain ⟨W,hW,hw⟩ := hu
  refine ⟨_,hW.view (he.prod (Wiring.refl _)),entries.mpr ?_⟩
  exact fun x t y => entries.mp hw (e x) t (e y)

end WithGradient

end UnitaryQFT.Readout
