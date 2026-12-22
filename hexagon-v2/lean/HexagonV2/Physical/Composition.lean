import HexagonV2.Physical.Device
import HexagonV2.Physical.Select
import HexagonV2.Simulation.Wires

/-!
# Composition of scheduled devices

The extra work registers are disjoint, including across inverse calls.
Both gate counts and depth bounds are charged for those inverse calls.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation HexagonV2.Twice
variable {W : Type} [Fintype W] [DecidableEq W] [Reg W]
  {D E : Device A} {η ε : ℝ} {M : Sq (A × W)}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem Builds.rename {e : B ≃ A} (h : Builds M g d) (he : Wiring e) :
    Builds (Simulation.view e M) g d := by
  exact h.view (he.prod (Wiring.refl W))

omit [Fintype A] [DecidableEq A] [Fintype B] [Fintype W] [DecidableEq W] in
theorem Builds.extend (h : Builds M g d) (B : Type) [Reg B] [DecidableEq B] :
    Builds (Simulation.extend B M) g d :=
  (h.right B).view (Wiring.assoc B A W)

omit [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] in
theorem Builds.extendLeft (h : Builds M g d) (B : Type) [Reg B] [DecidableEq B] :
    Builds (Simulation.extendLeft B M) g d :=
  (h.extend B).rename (Wiring.comm A B)

theorem Builds.regroup {M : Sq ((A × B) × W)} (h : Builds M g d) :
    Builds (Simulation.regroup M) g d :=
  h.reorder (Wiring.assoc A B W).symm

theorem Realized.seq (hD : Realized D g d) (hE : Realized E h t) :
    Realized (D.seq E) (g+h) (d+t) := by
  obtain ⟨r,hz,hw,hu⟩ := hD
  obtain ⟨s,hz',hw',hv⟩ := hE
  exact realized_matrix (by rw [zeros_prod,hz,hz'])
    (by rw [width_prod]; exact Nat.add_le_add hw hw')
    (((hu.left E.Work).seq (hv.extendLeft D.Work)).regroup)

omit [Fintype A] [DecidableEq A] in
theorem Realized.back (hD : Realized D g d) : Realized D.back (7*g) (7*d) := by
  obtain ⟨r,hz,hw,hu⟩ := hD
  exact realized_matrix hz (by omega) hu.adjoint

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem Realized.left (hD : Realized D g d) (B : Type) [Reg B] [DecidableEq B] :
    Realized (D.left B) g d := by
  obtain ⟨r,hz,hw,hu⟩ := hD
  exact realized_matrix hz hw (hu.extendLeft B)

omit [Fintype A] [DecidableEq A] in
theorem Realized.right (hD : Realized D g d) (B : Type) [Reg B] [DecidableEq B] :
    Realized (D.right B) g d := by
  obtain ⟨r,hz,hw,hu⟩ := hD
  exact realized_matrix hz hw (hu.extend B)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Realized.change {e : B ≃ A} (hD : Realized D g d) (he : Wiring e) :
    Realized (D.wire e e) g d := by
  obtain ⟨r,hz,hw,hu⟩ := hD
  exact realized_matrix hz hw (hu.rename he)

end HexagonV2.Physical
