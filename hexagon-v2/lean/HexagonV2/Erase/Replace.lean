import HexagonV2.Erase.Twirl
import HexagonV2.Simulation.Return

/-!
# Replacing both ideal product phases

The two calls use the same list of auxiliary wires. The second runs
backwards. All remaining operations are unitary and leave those extra
wires alone, so the total additional error is at most twice the joint
error of one call.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open HexagonV2.Simulation

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def onPair (B : Type) [DecidableEq B] (U : Sq ((A × A) × W)) :=
  view (Equiv.prodAssoc A A B).symm (extendLeft B U)

theorem usingPair {w : W} {U : Sq ((A × A) × W)} {F : Sq (A × A)}
    (h : Sim w U F η) (B : Type) [Fintype B] [DecidableEq B] :
    Sim w (onPair B U) (atPair B F) η :=
  (h.left B).reorder _

abbrev Aux (I : Type) (s : ℕ) (B : Type) := ListWord I s × ListWord I s × ListWord I s × B

variable {V : Sq (ListWord I s × B)} {U : Sq (Pair I s × W)} {w : W}

def firstCall (V : Sq (ListWord I s × B)) (U : Sq (Pair I s × W)) :=
  onLeft (finish V) W *
    onPair (ListWord I s × B)
      (U * onLeft (onRight (ListWord I s) (plusWords I s)) W)

theorem first_near (hv : IsIso V) (h : Sim w U (productPhase I s) η) :
    Sim w (firstCall V U) (base V) η :=
  (usingPair (h.before (plus_iso.onRight _)) _).after (finish_iso hv)

def secondCall (V : Sq (ListWord I s × B)) (U : Sq (Pair I s × W)) :=
  onPair (ListWord I s × ListWord I s × B) Uᴴ *
    (extend (ListWord I s) (firstCall V U) *
      onLeft (perm (plusFirst (ListWord I s) (ListWord I s × ListWord I s × B))) W)

theorem second_near (hv : IsIso V) (h : Sim w U (productPhase I s) η) :
    Sim w (secondCall V U) (adjusted (base V)) (η+η) :=
  (((first_near hv h).right _).before (perm_iso _)).combine (usingPair h.adjoint _)

def runBoth (V : Sq (ListWord I s × B)) (U : Sq (Pair I s × W)) :=
  let H := onLeft (plusWords I s) (Aux I s B)
  view (switch (ListWord I s) (ListWord I s × ListWord I s × B))
    (onLeft Hᴴ W * (secondCall V U * onLeft H W))

theorem replace_phases (hv : IsIso V) (h : Sim w U (productPhase I s) η) :
    Sim w (runBoth V U) (eraseUnit V) (η+η) := by
  have hh := plus_iso (I:=I) (s:=s) |>.onLeft (Aux I s B)
  have he := (((second_near hv h).before hh).after (adj_iso hh)).reorder
    (switch (ListWord I s) (ListWord I s × ListWord I s × B))
  unfold eraseUnit randomShift across
  rw [Matrix.mul_assoc]
  exact he

theorem actual_block (hv : IsIso V) (h : Sim w U (productPhase I s) η) (b : B) :
    ‖zeroBlock (init (ListWord I s) (eraseStart I s b,w)) (regroup (runBoth V U)) -
      (avg (hit V b) : ℂ) • transform I s‖ ≤ η+η := by
  rw [← shifted_block]
  exact (replace_phases hv h).block _

end HexagonV2.Erase
