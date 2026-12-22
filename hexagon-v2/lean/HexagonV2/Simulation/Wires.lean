import HexagonV2.Simulation.Compose

/-!
# Relabeling wires and adjoining spectators

The input and output layouts may be different. An extra register can be
hidden if the ideal circuit returns it to its original state.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

namespace Device
variable {D : Device A} {F G : Sq A}

def left (D : Device A) (B : Type) [DecidableEq B] : Device (A × B) :=
  ofMatrix D.blank (extendLeft B D.unitary)

def right (D : Device A) (B : Type) [DecidableEq B] : Device (B × A) :=
  ofMatrix D.blank (extend B D.unitary)

def back (D : Device A) : Device A := ofMatrix D.blank D.unitaryᴴ

def after (D : Device A) (G : Sq A) : Device A :=
  ofMatrix D.blank (onLeft G D.Work * D.unitary)

def before (D : Device A) (G : Sq A) : Device A :=
  ofMatrix D.blank (D.unitary * onLeft G D.Work)

def wire (D : Device A) (r c : B ≃ A) : Device B :=
  ofMatrix D.blank (D.unitary.submatrix (withWork D.Work r) (withWork D.Work c))

def hide (D : Device (A × B)) (b : B) : Device A :=
  ofMatrix (b,D.blank) (regroup D.unitary)

theorem implements.left (h : D.implements F η) (B : Type) [Fintype B] [DecidableEq B] :
    (D.left B).implements (onLeft F B) η := ofMatrix_implements ((sim h).left B)

theorem implements.right (h : D.implements F η) (B : Type) [Fintype B] [DecidableEq B] :
    (D.right B).implements (onRight B F) η := ofMatrix_implements ((sim h).right B)

theorem implements.back (h : D.implements F η) :
    D.back.implements Fᴴ η := ofMatrix_implements (sim h).adjoint

theorem implements.after (h : D.implements F η) (hg : IsIso G) :
    (D.after G).implements (G * F) η := ofMatrix_implements ((sim h).after hg)

theorem implements.before (h : D.implements F η) (hg : IsIso G) :
    (D.before G).implements (F * G) η := ofMatrix_implements ((sim h).before hg)

theorem implements.wire (h : D.implements F η) (r c : B ≃ A) :
    (D.wire r c).implements (F.submatrix r c) η :=
  ofMatrix_implements ⟨h.actual.coords _ _,h.ideal.coords _ _,h.nonneg,joint_wire _ _ h.error⟩

theorem implements.hide {T : Sq (A × B)} {D : Device (A × B)}
    (h : D.implements T η) (hf : IsIso F) (b : B) (k : T * init A b = init A b * F) :
    (D.hide b).implements F η := by
  have hh : Sim b T F 0 := by
    refine ⟨h.ideal,hf,le_rfl,?_⟩
    rw [k]; intro x; simp [len]
  exact ofMatrix_implements (by simpa only [add_zero] using narrow (sim h) hh)

end Device

end HexagonV2.Simulation
