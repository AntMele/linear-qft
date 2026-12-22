import HexagonV2.Physical.List
import HexagonV2.Simulation.Device

/-!
# A physical implementation of a circuit with explicit working space

The logical work register and the extra space for realizing the gates
are counted separately. Each is bounded by the size parameter.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation

def Realized (D : Device A) (g d : ℕ) : Prop :=
  ∃ _ : Reg D.Work, D.blank = zeros D.Work ∧ width D.Work ≤ g ∧ Builds D.unitary g d

omit [Fintype A] [DecidableEq A] in
theorem Realized.mono {D : Device A} (h : Realized D g d) (hg : g ≤ a) (hd : d ≤ b) :
    Realized D a b := by
  obtain ⟨r,hz,hw,hu⟩ := h
  exact ⟨r,hz,hw.trans hg,hu.mono hg hd⟩

omit [Fintype A] [DecidableEq A] in
theorem realized_matrix {w : B} {U : Sq (A × B)} (hz : w = zeros B)
    (hw : width B ≤ g) (hu : Builds U g d) :
    Realized (Device.ofMatrix w U) g d := ⟨inferInstanceAs (Reg B),hz,hw,hu⟩

end HexagonV2.Physical
