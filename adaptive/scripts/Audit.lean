import LinearQFT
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
    if (`LinearQFT).isPrefixOf mod then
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

-- Keep the principal results visible in the log after checking every declaration.
#print axioms LinearQFT.controller_schedule
#print axioms LinearQFT.optimal_approximate_qft
#print axioms LinearQFT.Blocks.Layout.implementation
#print axioms LinearQFT.Blocks.Layout.implementation_at_accuracy
#print axioms LinearQFT.choi_preparation
#print axioms LinearQFT.imperfect_states
#print axioms LinearQFT.Factory.twoReads_clean
#print axioms LinearQFT.Factory.twoReads_record
#print axioms LinearQFT.recovery_from_modular_syndromes
#print axioms LinearQFT.ideal_checks
#print axioms LinearQFT.one_round
#print axioms LinearQFT.BitCode.construction
#print axioms LinearQFT.uniform_factory
#print axioms LinearQFT.Physical.lower
#print axioms LinearQFT.Physical.cheap_mass
#print axioms LinearQFT.Physical.positive_branch
#print axioms LinearQFT.adaptive_lower_bound
#print axioms LinearQFT.replacement_statistics
#print axioms LinearQFT.CloseOnStates.data
#print axioms LinearQFT.compilation_budget
#print axioms LinearQFT.Process.diamond_le
#print axioms LinearQFT.NormCheck.standard
#print axioms LinearQFT.operator_error_iff
#print axioms LinearQFT.Process.channel_iff
#print axioms LinearQFT.paper_statement

-- These type checks fail if an extra hypothesis is added to either theorem.
open LinearQFT Filter Polynomial in
example (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    let ε := fun n : ℕ => (p.eval (n:ℝ))⁻¹
    AdaptiveUpper ε ∧ AdaptiveLower ε :=
  optimal_approximate_qft p hd hl

open LinearQFT LinearQFT.Control Filter Polynomial in
example (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ (C : Controller) (g d a : ℕ), 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      let ε := (p.eval (n:ℝ))⁻¹
      let δ := 1 / (2 * ((g*n : ℕ) : ℝ)^d)
      1 ≤ g*n ∧ δ ≤ ε/2 ∧
      ∃ F : Process (Word n) (Word n),
        F.TP ∧ Implements C F (g*n) (a*bits n^2) ∧
        F.DiamondLE (fourierChannel n) (ε/2) ∧
        ∀ H, CloseOnStates H F δ → CloseOnStates H (fourierChannel n) ε :=
  compilation_budget p hd hl

-- Check the joint statement directly, independently of AdaptiveUpper and
-- AdaptiveLower. Spell out the bit length, target channel and cost per step.
open LinearQFT LinearQFT.Control LinearQFT.Assembly Filter Polynomial in
example (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ (C : Controller) (G A T B : ℕ), ∀ᶠ n : ℕ in atTop,
      let L := Nat.log 2 n + 1
      let ε := (p.eval (n : ℝ))⁻¹
      let target := Process.single (qft n)
      C.header.work n + C.steps n * (64 * C.wordBits n) ≤ T*n*L ∧
      C.WorksIn n (B*L^2) ∧
      (∃ (F : Process (Word n) (Word n)) (S : Set Wire) (t : F.Outcome → Tape),
        F.Channel ∧ F.diamond target ≤ ε/2 ∧
        S.Finite ∧ S.ncard ≤ A*L^2 ∧ Good S (word data n) ∧
        Exec S S (word data n) (word data n) F t ∧
        C.traces n = Set.range t ∧ Causal (C.traces n) ∧
        (∀ w, ∃! i, Follows w (t i)) ∧
        (∀ i, Fits (S ∪ Set.range (word data n)) (t i)) ∧
        (∀ i, Physical.count (t i) ≤ G*n) ∧
        (∃ i, 0 < F.probability (pureState (basis 0)) i ∧ n ≤ 2*Physical.count (t i))) ∧
      ∀ (F : Process (Word n) (Word n)) (q : ℕ),
        F.Channel → F.diamond target ≤ ε →
        (∀ (S R : Set Wire) (t : F.Outcome → Tape),
          Exec S R (word data n) (word data n) F t → (∀ i, Physical.count (t i) ≤ q) →
          n ≤ 2*q) ∧ (Locality.RunsIn F q → n ≤ 2*q) :=
  paper_statement p hd hl
