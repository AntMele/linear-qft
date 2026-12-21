import UnitaryQFT
import Lean.Util.CollectAxioms

/-!
Run after building the library. Visit the dependencies of every declaration
from every imported project module, including the private declarations.
Share the traversal between roots so a large proof is visited only once.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut modules := 0
  let mut state : CollectAxioms.State := {}
  for mod in env.header.moduleNames do
    if (`LinearQFT).isPrefixOf mod || (`UnitaryQFT).isPrefixOf mod then
      modules := modules + 1
      let some i := env.getModuleIdx? mod | throwError "module missing: {mod}"
      for decl in env.header.moduleData[i.toNat]!.constants do
        let (_, newState) := ((CollectAxioms.collect decl.name).run env).run state
        state := newState
        checked := checked + 1
  unless checked > 0 do throwError "No project declarations were checked"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked {checked} declarations from {modules} modules. Axioms: {state.axioms}"

#print axioms UnitaryQFT.gate_lower
#print axioms UnitaryQFT.upper_of_layers
#print axioms UnitaryQFT.overlapping
#print axioms UnitaryQFT.Batch.product_phase_bound
#print axioms UnitaryQFT.word_averaging

#print axioms UnitaryQFT.controlled_gate_lower
#print axioms UnitaryQFT.Alphabet.of_gates
#print axioms UnitaryQFT.normalized_overlap
#print axioms UnitaryQFT.Batch.codes_exist
#print axioms UnitaryQFT.Batch.Codes.error
#print axioms UnitaryQFT.Subword.estimate_transitions
#print axioms UnitaryQFT.Subword.recovery_failure
#print axioms UnitaryQFT.Taylor.ideal_accuracy
#print axioms UnitaryQFT.Dyadic.ideal_joint
#print axioms UnitaryQFT.Dyadic.ideal_arbitrary
#print axioms UnitaryQFT.Dyadic.finite_upper
#print axioms UnitaryQFT.Dyadic.finite_exponential

-- Check the hypotheses as well as the axiom dependencies.
open UnitaryQFT LinearQFT LinearQFT.Circuit in
example {B : Type} [Reg B] [Fintype B] [DecidableEq B]
    {n g : ℕ} {W : Sq (Word n × B)} {z : B}
    (h : Compiler.Discrete W g)
    (he : Process.diamond (reduced W z) (fourierChannel n) < 1) : n ≤ g :=
  gate_lower h he

open UnitaryQFT in
example {K G n : ℕ} {ε : ℝ} (h : Layers K G) (hk : 0 < K)
    (hn : 0 < n) (hε : 0 < ε) :
    Target n (precision ε) (8*K) (calibratedFactor G) ε ∧
    ControlledTarget n (precision ε) (8*K) (calibratedFactor G) ε :=
  upper_of_layers h hk hn hε

open UnitaryQFT LinearQFT LinearQFT.Circuit in
example {B : Type} [Reg B] [Fintype B] [DecidableEq B]
    {n g : ℕ} {W : Sq ((Bool × Word n) × B)} {z : B}
    (h : Compiler.Discrete W g)
    (he : Process.diamond (reduced W z) (Process.single (ctrl (qft n))) < 1) : n ≤ g :=
  controlled_gate_lower h he

open UnitaryQFT LinearQFT in
example (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    (Dyadic.ideal n (precision ε)).TP ∧
    Process.diamond (Dyadic.ideal n (precision ε)) (fourierChannel n) ≤ ε :=
  Dyadic.ideal_arbitrary n he

open UnitaryQFT in
example {K G : ℕ} (h : Dyadic.FiniteImplementation K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) :=
  Dyadic.finite_upper h

open UnitaryQFT LinearQFT in
example {K G : ℕ} (h : Dyadic.FiniteImplementation K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Implements (qft n) (1 / (2:ℝ)^n) (C*n) (C*n) ∧
      Implements (ctrl (qft n)) (1 / (2:ℝ)^n) (C*n) (C*n) :=
  Dyadic.finite_exponential h
