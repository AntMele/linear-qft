import HexagonV2.Simulation.Return

/-!
# Data and workspace of a circuit

The work type is kept inside the description so that a later circuit
can reuse a subroutine without unfolding its entire register layout.
-/

noncomputable section
namespace HexagonV2.Simulation
open HexagonV2.Twice HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

structure Device (A : Type) where
  Work : Type
  [finite : Fintype Work]
  [decide : DecidableEq Work]
  blank : Work
  unitary : Sq (A × Work)

attribute [instance] Device.finite Device.decide

def Device.implements (D : Device A) (F : Sq A) (η : ℝ) :=
  Sim D.blank D.unitary F η

def Device.channel (D : Device A) :=
  reduced D.unitary D.blank

theorem Device.diamond {D : Device A} {F : Sq A} (h : D.implements F η) :
    Process.diamond D.channel (Process.single F) ≤ 2*η :=
  joint_diamond h.actual h.ideal h.nonneg h.error

def Device.ofMatrix (w : W) (U : Sq (A × W)) : Device A where
  Work := W
  blank := w
  unitary := U

theorem Device.ofMatrix_implements {w : W} {U : Sq (A × W)} {F : Sq A}
    (h : Sim w U F η) : (Device.ofMatrix w U).implements F η := h

theorem Device.sim {D : Device A} {F : Sq A} (h : D.implements F η) :
    Sim D.blank D.unitary F η := h

end HexagonV2.Simulation
