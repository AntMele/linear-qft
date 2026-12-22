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

#print axioms UnitaryQFT.circuit_bounds_of_subwords
#print axioms UnitaryQFT.Dyadic.conditional_circuit_bounds
#print axioms UnitaryQFT.Dyadic.sampling_of_requests
#print axioms UnitaryQFT.Voting.concrete
#print axioms UnitaryQFT.Voting.independent_bits
#print axioms UnitaryQFT.Voting.recursive_code
#print axioms UnitaryQFT.Voting.physical_encoder
#print axioms UnitaryQFT.Voting.estimates

open UnitaryQFT in
example {g N G : ℕ} (h : ProductPhaseBound g) (f : FourierOverlapBound N G) :
    ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
      (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n)) :=
  circuit_bounds_of_subwords h f

open UnitaryQFT LinearQFT LinearQFT.Circuit Subword in
example (k : ℕ) (hk : 2 ≤ k) (ht : 20 ≤ Nat.clog 2 (Nat.clog 2 k)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Fin k ↪ I)
      (enc : Bits k → I → Bool) (dec : (I → Bool) → Bits k),
      Fintype.card I ≤ 4*k ∧
      Alphabet (move (Encoding.write enc)) (14616*k) (1624*k) ∧
      (∀ x i, enc x (a i) = x i) ∧
      (∀ (x y : Bits k) j, enc (fun i => Bool.xor (x i) (y i)) j = Bool.xor (enc x j) (enc y j)) ∧
      ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 :=
  Voting.physical_encoder hk ht

#print axioms UnitaryQFT.ProductPhaseBound.layer
#print axioms UnitaryQFT.overlap_of_erasure
#print axioms UnitaryQFT.circuit_bounds_of_erasure

open UnitaryQFT LinearQFT in
example {g N b : ℕ} (h : ProductPhaseBound g) (f : LabelErasureBound N b) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      Implements (qft n) (1 / (2:ℝ)^n) (C*n) (C*n) ∧
      Implements (ctrl (qft n)) (1 / (2:ℝ)^n) (C*n) (C*n) := by
  obtain ⟨C,_,hc⟩ := circuit_bounds_of_erasure h f
  exact ⟨C,hc⟩

#print axioms UnitaryQFT.Twirl.staged_test
#print axioms UnitaryQFT.Twirl.erase_label
#print axioms UnitaryQFT.readout_code
#print axioms UnitaryQFT.circuit_bounds_of_readout

open UnitaryQFT in
example {g N b : ℕ} (h : ProductPhaseBound g) (f : ReadoutBound N b) :
    ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
      (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n)) :=
  circuit_bounds_of_readout h f

#print axioms UnitaryQFT.Voting.physical_direct
#print axioms UnitaryQFT.Readout.scan_cost_tight
#print axioms UnitaryQFT.Readout.error_identity
#print axioms UnitaryQFT.Readout.inverse_layer
#print axioms UnitaryQFT.Readout.direct_erasure
#print axioms UnitaryQFT.Product.Trial.compile
#print axioms UnitaryQFT.circuit_bounds_of_groups
#print axioms UnitaryQFT.circuit_bounds_of_trials

open UnitaryQFT UnitaryQFT.Dyadic in
example {p : ℕ} (hp : UnitaryQFT.Readout.threshold ≤ p) :
    Erases (wordWidth p) (pairIndex p+1)
      ((131000000+(10810000+40000*Nat.clog 2 (Nat.clog 2 (pairIndex p+1))))*2^p) :=
  UnitaryQFT.Readout.direct_erasure hp

open UnitaryQFT in
example {a b g : ℕ}
    (h : ∀ n l : ℕ, a*(l+1) ≤ n → 1 ≤ n → Nonempty (Product.Trial n l (g*n)))
    (f : Readout.LinearGroups b) :
    ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
      (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n)) :=
  circuit_bounds_of_trials h f

#print axioms UnitaryQFT.Readout.physical_lift
#print axioms UnitaryQFT.Readout.physical_erasure
#print axioms UnitaryQFT.Voting.Partitions.Passes.total
#print axioms UnitaryQFT.circuit_bounds_of_passes

open UnitaryQFT in
example {a b g : ℕ}
    (cyclic : ∀ n l : ℕ, b*(l+1) ≤ n → 1 ≤ n → Nonempty (Product.Trial n l (g*n)))
    (passes : CompressedPasses a) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (C*n) (C*n) := by
  obtain ⟨C,_,h⟩ := circuit_bounds_of_passes cyclic passes
  exact ⟨C,h⟩

#print axioms UnitaryQFT.Product.schoolbook_space
#print axioms UnitaryQFT.FiniteWidth.of_product
#print axioms UnitaryQFT.FiniteWidth.finite_upper
#print axioms UnitaryQFT.FiniteWidth.finite_exponential
#print axioms UnitaryQFT.FiniteWidth.space_upper
#print axioms UnitaryQFT.FiniteWidth.space_exponential

open UnitaryQFT LinearQFT in
example {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let b := precision ε + Nat.clog 2 (2*n)
    Implements (qft n) ε (6000000000000*b*(n+precision ε)) (2100*b) ∧
    Implements (ctrl (qft n)) ε (6000000000000*b*(n+precision ε)) (2100*b) :=
  FiniteWidth.space_upper hn hε

open UnitaryQFT LinearQFT in
example {n : ℕ} (hn : 0 < n) :
    Implements (qft n) (1/(2:ℝ)^n) (24000000000000*n^2) (4200*n) ∧
    Implements (ctrl (qft n)) (1/(2:ℝ)^n) (24000000000000*n^2) (4200*n) :=
  FiniteWidth.space_exponential hn

#print axioms UnitaryQFT.Readout.groups
#print axioms UnitaryQFT.Voting.physical_linear
#print axioms UnitaryQFT.Readout.linear_physical
#print axioms UnitaryQFT.circuit_bounds_of_product
#print axioms UnitaryQFT.circuit_bounds_of_cyclic
#print axioms UnitaryQFT.Product.Cyclic.recursive_trial
#print axioms UnitaryQFT.Arithmetic.karatsuba
#print axioms UnitaryQFT.Arithmetic.product
#print axioms UnitaryQFT.FiniteWidth.subquadratic
#print axioms UnitaryQFT.FiniteWidth.subquadratic_exponential

open UnitaryQFT in
example {g : ℕ} (h : ProductPhaseBound g) :
    ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
      (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n)) :=
  circuit_bounds_of_product h

open UnitaryQFT in
example : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    Both n (1/(2:ℝ)^n) (C*3^Nat.clog 2 n) (C*3^Nat.clog 2 n) :=
  FiniteWidth.subquadratic_exponential

#print axioms UnitaryQFT.Product.Cyclic.Sample.screens_sparse
#print axioms UnitaryQFT.Product.Cyclic.Sample.wired_trial
#print axioms UnitaryQFT.Product.Cyclic.Modular.flat_address
#print axioms UnitaryQFT.Product.Cyclic.Modular.addition_gates
#print axioms UnitaryQFT.Product.Mask.translate_gates
#print axioms UnitaryQFT.Product.Mask.joint_constants
#print axioms UnitaryQFT.Product.Residual.mask_bounds
#print axioms UnitaryQFT.Product.Residual.second_tails
#print axioms UnitaryQFT.Product.Residual.combine

#print axioms UnitaryQFT.Product.Cyclic.Sample.screen_bits
#print axioms UnitaryQFT.Product.Cyclic.Sample.rectangular_shifts
#print axioms UnitaryQFT.Seed.padded_common
#print axioms UnitaryQFT.Seed.voting_family
#print axioms UnitaryQFT.Product.Residual.physical_mask

#print axioms UnitaryQFT.Encoding.population
#print axioms UnitaryQFT.Seed.reject_eq
#print axioms UnitaryQFT.Seed.reject_gates

#print axioms Cslib.Ramanujan.exists_bipartite_ramanujan_family
#print axioms UnitaryQFT.Product.Cyclic.Base.graph_family
#print axioms UnitaryQFT.Product.Cyclic.Base.GraphFamily.matchings
#print axioms UnitaryQFT.Product.Cyclic.Converse.energy
#print axioms UnitaryQFT.Product.Cyclic.Converse.complex_energy
#print axioms UnitaryQFT.Product.Cyclic.FixedLift.graph_exists
#print axioms UnitaryQFT.Product.Cyclic.FixedLift.dyadic_tests
#print axioms UnitaryQFT.Product.Cyclic.Fixed.wired_trial
#print axioms UnitaryQFT.Product.Cyclic.Fixed.eventual_dyadic_sizes
#print axioms UnitaryQFT.Product.Cyclic.Fixed.chunk_wiring
#print axioms UnitaryQFT.Product.Cyclic.Fixed.screen_bits
#print axioms UnitaryQFT.Product.Cyclic.Fixed.fixed_rate
#print axioms UnitaryQFT.Product.Cyclic.Fixed.assemble
#print axioms UnitaryQFT.Preprocessing.simulation_cost
#print axioms UnitaryQFT.Preprocessing.Table.short_tables
#print axioms UnitaryQFT.Preprocessing.listing_cost
#print axioms UnitaryQFT.Preprocessing.polynomial_listing
#print axioms UnitaryQFT.Preprocessing.exponential_listing
#print axioms UnitaryQFT.Product.Transfer.slice_formula
#print axioms UnitaryQFT.Product.Transfer.positive_residual
#print axioms UnitaryQFT.Product.Transfer.perturbed_spectral
#print axioms UnitaryQFT.Product.Transfer.mixed_close
#print axioms UnitaryQFT.Product.Represent.transfer
#print axioms UnitaryQFT.Product.Represent.mask_approx
#print axioms UnitaryQFT.Product.Represent.unshifted
#print axioms UnitaryQFT.Product.Represent.both_cost
#print axioms UnitaryQFT.Product.Represent.both_stable
#print axioms UnitaryQFT.Product.Represent.masked_from_transcripts
#print axioms UnitaryQFT.Product.Transfer.masked_second
#print axioms UnitaryQFT.Product.Cyclic.Fixed.paper_sizes
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.listed_accurate
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.truncation
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.finite_sampler
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.Sampler.select
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.amplify_half
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.of_selection
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.finite_correction
#print axioms UnitaryQFT.Product.Cyclic.Fixed.MaskInput.correlate
#print axioms UnitaryQFT.Product.Cyclic.Fixed.TranscriptMask.dyadic
#print axioms UnitaryQFT.Product.Cyclic.Fixed.from_correlation
#print axioms UnitaryQFT.Product.Cyclic.Fixed.transcript
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.readAt_linear
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.digit_bound
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.trial_error
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.send_encodes
#print axioms UnitaryQFT.Product.Cyclic.Fixed.Tiny.send_cost
#print axioms UnitaryQFT.Product.Cyclic.Fixed.linear_selection
#print axioms UnitaryQFT.Product.Cyclic.Fixed.local_phases
#print axioms UnitaryQFT.Product.Cyclic.Fixed.product_linear
#print axioms UnitaryQFT.circuit_bounds
#print axioms UnitaryQFT.linear_gate_bound
#print axioms UnitaryQFT.either_lower
#print axioms UnitaryQFT.optimal_exponential
#print axioms UnitaryQFT.optimal_rate
#print axioms UnitaryQFT.Preprocessing.gate_list_with
#print axioms UnitaryQFT.Preprocessing.realize_list
#print axioms UnitaryQFT.Preprocessing.run_iso
#print axioms UnitaryQFT.Preprocessing.Binary.decode_write
#print axioms UnitaryQFT.Preprocessing.Binary.backwards_correct
#print axioms UnitaryQFT.Preprocessing.Emit.bound
#print axioms UnitaryQFT.Preprocessing.Emit.first_halt
#print axioms UnitaryQFT.Preprocessing.Rad.nonneg_iff
#print axioms UnitaryQFT.Preprocessing.exactQft_val
#print axioms UnitaryQFT.Preprocessing.exactRun_val
#print axioms UnitaryQFT.Preprocessing.test_iff
#print axioms UnitaryQFT.Preprocessing.normTest_sound
#print axioms UnitaryQFT.Preprocessing.normTest_complete
#print axioms UnitaryQFT.Preprocessing.TargetData.Valid.complete_search
#print axioms UnitaryQFT.Preprocessing.TargetData.Valid.sound
#print axioms UnitaryQFT.Preprocessing.Generate.bounded
#print axioms UnitaryQFT.Preprocessing.Generate.correct
#print axioms UnitaryQFT.Preprocessing.discard_load
#print axioms UnitaryQFT.Preprocessing.Generate.uniform
#print axioms UnitaryQFT.Preprocessing.Generate.arbitrary
#print axioms UnitaryQFT.Preprocessing.Generate.streams
#print axioms UnitaryQFT.Preprocessing.Generate.serialize
#print axioms UnitaryQFT.Preprocessing.Seed.correct
#print axioms UnitaryQFT.Preprocessing.Seed.word_tables
#print axioms UnitaryQFT.Preprocessing.Exact.Run.simulate
#print axioms UnitaryQFT.Preprocessing.Search.beyond_seed
#print axioms UnitaryQFT.Preprocessing.Search.beyond_quasilinear
#print axioms UnitaryQFT.Preprocessing.Seed.selected_word_tables
#print axioms UnitaryQFT.Preprocessing.Seed.checkDiagonal_iff
#print axioms UnitaryQFT.Preprocessing.Graph.network_correct
#print axioms UnitaryQFT.Preprocessing.Graph.bound_seed
#print axioms UnitaryQFT.Preprocessing.Graph.seed_search
#print axioms UnitaryQFT.Preprocessing.OnWires.backward
#print axioms UnitaryQFT.Preprocessing.Schedule.correct
#print axioms UnitaryQFT.Preprocessing.Schedule.deliver_correct
#print axioms UnitaryQFT.Preprocessing.Schedule.repeated_calls
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Packed.replicate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Reduction.gather
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Reduction.report
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Blocks.localPhase
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.gap
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.validBits
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.assignJobs
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.replyJobs
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.lookupJobs
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.invoice
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Blocks.factors
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Blocks.slots
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.routing
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.sampleKey
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.binary
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.groupCode
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Slots.firstCode
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Slots.change
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.FastNat.edges
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.setRows
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.sampleCode
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.signCode
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.writeFields
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.loadFields
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.signed
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.payload
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.batch
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.signedProducts
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.InputsReady.generate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.printLayers
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.GatePages.lists
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.readHeader
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.PreparedBank.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.PreparedBank.size
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.NetworkSize.levels
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.tower
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.encoder
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.first
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.second
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.three
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Plans.evaluate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.arguments
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.products
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.SeedAccess.localList
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasPorts.localProducts
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.denseMany
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.requested
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.sampler
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.table
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.unaryMask
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.unaryLength
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.passed
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.sample
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.inverse
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.TwoPages.access
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.TwoPages.entry_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Fraction.lookup
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.normalize
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.FastNat.extent
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.FastNat.multiplicity
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.tuned
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.repeatAt
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.liftBatch
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.transform
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.group
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.productBatch
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.fourierBatch
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.InputsReady.layers
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.before
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.halves
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.layer
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.merge
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.sort
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.route
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.scan
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.lookup
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.query
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.markAll
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.FastNat.iterate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Builds.loop
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.restore
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.generateLevels
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Plans.iterate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.iterate
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Access.job
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Access.route
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.transmit
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Access.move
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.access
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.pack
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.reply
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.forward
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.HasGraph.reverse
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.graphQuery_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.graphQuery_cost
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.withGraph_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.FastNat.erase
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Plans.distribute
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.addition
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.every
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Blocks.amp
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Pins.act
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Blocks.product
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Lists.flatMap
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Lists.compare
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.pool
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.add
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.amplify
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Generates.conditional
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.gather
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.choose
#print axioms UnitaryQFT.Preprocessing.Wired.Printer.Codes.test
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.available
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.distance_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.paid_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.space_le
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.acceptance_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Omitted.input_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.average_close
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.run_size
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.run_close
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.entry_error
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.operator_error
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.correct
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.scaled_verified
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.emit_verified
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.Family.raw
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.Family.short_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.Family.correct
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.Family.outer
#print axioms UnitaryQFT.Preprocessing.Wired.Sandwich.constructed
#print axioms UnitaryQFT.Preprocessing.Wired.Checks.expected
#print axioms UnitaryQFT.Preprocessing.Wired.Checks.lower
#print axioms UnitaryQFT.Preprocessing.Wired.Checks.credit_small
#print axioms UnitaryQFT.Preprocessing.Wired.Checks.payment
#print axioms UnitaryQFT.Preprocessing.Wired.Checks.k_fits
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.coin_iff
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.probability_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.accuracy
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.canonical
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.error
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.scaled
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.sum_error
#print axioms UnitaryQFT.Preprocessing.Wired.Payment.scalar_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Panels.together
#print axioms UnitaryQFT.Preprocessing.Wired.Panels.experiment
#print axioms UnitaryQFT.Preprocessing.Wired.Panels.minimum
#print axioms UnitaryQFT.Preprocessing.Wired.Panels.panel_le
#print axioms UnitaryQFT.Preprocessing.Wired.ViewBits.restricted
#print axioms UnitaryQFT.Preprocessing.Wired.ViewBits.entire
#print axioms UnitaryQFT.Preprocessing.Wired.ViewBits.reads
#print axioms UnitaryQFT.Preprocessing.Wired.ViewBits.pitch_le
#print axioms UnitaryQFT.Preprocessing.Wired.Distant.main_product
#print axioms UnitaryQFT.Preprocessing.Wired.Distant.omitted
#print axioms UnitaryQFT.Preprocessing.Wired.Distant.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Distant.experiment
#print axioms UnitaryQFT.Preprocessing.Wired.Distant.pitch_le
#print axioms UnitaryQFT.Preprocessing.Wired.Grouped.envelope
#print axioms UnitaryQFT.Preprocessing.Wired.Grouped.expansion
#print axioms UnitaryQFT.Preprocessing.Wired.Grouped.cut_error
#print axioms UnitaryQFT.Preprocessing.Wired.Grouped.round_error
#print axioms UnitaryQFT.Preprocessing.Wired.Grouped.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Probes.left_end
#print axioms UnitaryQFT.Preprocessing.Wired.Probes.Window.effect_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Probes.Window.min_pair
#print axioms UnitaryQFT.Preprocessing.Wired.Probes.Window.min_far
#print axioms UnitaryQFT.Preprocessing.Wired.Probes.Window.response_eq
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.reindex
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.sum_pairs
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.residual_eq
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.labels
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.decomposition
#print axioms UnitaryQFT.Preprocessing.Wired.BitPairs.budget
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.shrink
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.compatible
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.slot_count
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.distribution
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.number
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.issued
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.same
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Aligned.ledger_width
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.digits_spec
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.bill_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.identity
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.expectation
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.discarded
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.average_piece
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.factorial_error
#print axioms UnitaryQFT.Preprocessing.Wired.Quotients.verified
#print axioms UnitaryQFT.Preprocessing.PiTable.verified
#print axioms UnitaryQFT.Preprocessing.PiTable.divide_bound
#print axioms UnitaryQFT.Preprocessing.PiTable.tree_spec
#print axioms UnitaryQFT.Preprocessing.PiTable.arctan_bound
#print axioms UnitaryQFT.Preprocessing.PiTable.compute_budget
#print axioms UnitaryQFT.Preprocessing.Wired.Circle.weighted
#print axioms UnitaryQFT.Preprocessing.Wired.Circle.response_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Circle.accepts_iff
#print axioms UnitaryQFT.Preprocessing.Wired.Circle.expectation
#print axioms UnitaryQFT.Preprocessing.Wired.Circle.small_charge
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.height_perm
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.unique
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.exact_weight
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.factors
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.factorials
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.tax_le
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.cost_le
#print axioms UnitaryQFT.Preprocessing.Wired.Multiplicity.correct_total
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.power_exact
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.kernel_mean
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.panel_mean
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.mass_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.replicated
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.tails_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.factors_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.evaluate
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.scalar_error
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.adjust_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Tiles.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Retain.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Retain.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Retain.scaled_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Crossing.crossings
#print axioms UnitaryQFT.Preprocessing.Wired.Crossing.expectation
#print axioms UnitaryQFT.Preprocessing.Wired.Crossing.sum_error
#print axioms UnitaryQFT.Preprocessing.Wired.Crossing.normalize
#print axioms UnitaryQFT.Preprocessing.Wired.Banks.pad_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Banks.connect_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Banks.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Banks.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Wide.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Wide.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Words.combine_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Words.ready
#print axioms UnitaryQFT.Preprocessing.Wired.Words.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Events.allocation
#print axioms UnitaryQFT.Preprocessing.Wired.Routing.available
#print axioms UnitaryQFT.Preprocessing.Wired.Routing.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Routing.lookup_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Routing.register_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Gaps.masks_avg
#print axioms UnitaryQFT.Preprocessing.Wired.Gaps.code
#print axioms UnitaryQFT.Preprocessing.Wired.Lottery.label_avg
#print axioms UnitaryQFT.Preprocessing.Wired.Lottery.trial_avg
#print axioms UnitaryQFT.Preprocessing.Wired.Lottery.weighted
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.localPhase
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.basic
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.dyadic
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.binomial
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.sorted
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.any_long
#print axioms UnitaryQFT.Preprocessing.Wired.Drawing.merge
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.collected
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.independent
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.weight_pull
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.generated
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Gather.generate
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.uniform
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.charge
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.probability
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.header_budget
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.slots_of_cutoff
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.error_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.sum_effect
#print axioms UnitaryQFT.Preprocessing.Wired.Strips.part_sum
#print axioms UnitaryQFT.Preprocessing.Wired.Replicate.correct
#print axioms UnitaryQFT.Preprocessing.Wired.Replicate.cost_le
#print axioms UnitaryQFT.Preprocessing.Wired.Replicate.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Replicate.generated
#print axioms UnitaryQFT.Precision.small_exact
#print axioms UnitaryQFT.exact_qft_iff
#print axioms UnitaryQFT.exact_controlled_iff
#print axioms UnitaryQFT.Precision.norm_gap
#print axioms UnitaryQFT.Precision.propagate
#print axioms UnitaryQFT.Precision.budget_bound
#print axioms UnitaryQFT.Precision.list_gap
#print axioms UnitaryQFT.Precision.circuit_gap
#print axioms UnitaryQFT.Precision.qft_pass
#print axioms UnitaryQFT.Precision.controlled_pass
#print axioms UnitaryQFT.precision_lower
#print axioms UnitaryQFT.precision_joint_lower
#print axioms UnitaryQFT.controlled_precision_lower
#print axioms UnitaryQFT.controlled_precision_joint_lower
#print axioms UnitaryQFT.either_precision_joint
#print axioms UnitaryQFT.optimal_precision
#print axioms UnitaryQFT.TCount.Four.excess_check
#print axioms UnitaryQFT.TCount.Protocol.forced
#print axioms UnitaryQFT.TCount.Protocol.lower
#print axioms UnitaryQFT.TCount.pauli_measure
#print axioms UnitaryQFT.TCount.Tdag_paid
#print axioms UnitaryQFT.TCount.Protocol.expected_lower
#print axioms UnitaryQFT.TCount.Protocol.worst_le_of_cap
#print axioms UnitaryQFT.TCount.Protocol.expected_le_worst
#print axioms UnitaryQFT.optimal_adaptive_T

-- Check the joint statement for both transforms, with no synthesis premises.
open UnitaryQFT LinearQFT in
example : ∃ C : ℕ, ∀ n : ℕ, 4 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
    Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) ∧
    GateLower (qft n) ε (n + precision ε) ∧
    GateLower (ctrl (qft n)) ε (n + precision ε) :=
  optimal_precision
#print axioms UnitaryQFT.Preprocessing.Wired.Layer.transform_close
#print axioms UnitaryQFT.Preprocessing.Wired.Layer.group_size
#print axioms UnitaryQFT.Preprocessing.Wired.Layer.computed
#print axioms UnitaryQFT.Preprocessing.Wired.Layer.settings
#print axioms UnitaryQFT.Preprocessing.Wired.Layer.Settings.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Correction.cut_error
#print axioms UnitaryQFT.Preprocessing.Wired.Correction.cancel
#print axioms UnitaryQFT.Preprocessing.Wired.Correction.joint_approx
#print axioms UnitaryQFT.Preprocessing.Wired.Correction.settings
#print axioms UnitaryQFT.Preprocessing.Wired.Correction.Settings.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Sampling.expectation
#print axioms UnitaryQFT.Preprocessing.Wired.Sampling.inverse
#print axioms UnitaryQFT.Preprocessing.Wired.Unary.length_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Slot.label_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Slot.once_has
#print axioms UnitaryQFT.Preprocessing.Wired.Slot.approx
#print axioms UnitaryQFT.Preprocessing.Wired.Slot.size
#print axioms UnitaryQFT.Preprocessing.Wired.Digits.signed
#print axioms UnitaryQFT.Preprocessing.Wired.Digits.answer_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Digits.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Digits.verified
#print axioms UnitaryQFT.Preprocessing.Wired.Reciprocal.power_sum
#print axioms UnitaryQFT.Preprocessing.Wired.Reciprocal.digit_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Reciprocal.batch_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Reciprocal.truncation
#print axioms UnitaryQFT.Preprocessing.Wired.Reciprocal.calibrated
#print axioms UnitaryQFT.Preprocessing.Wired.Select.multiselect
#print axioms UnitaryQFT.Preprocessing.Wired.Select.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Select.marked_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Select.hybrid_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Select.hybridCode
#print axioms UnitaryQFT.Preprocessing.Wired.Select.Ready.charge
#print axioms UnitaryQFT.Preprocessing.Wired.Select.sized
#print axioms UnitaryQFT.Preprocessing.Wired.Select.sampler
#print axioms UnitaryQFT.Preprocessing.Wired.Order.sort_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Order.query_ok
#print axioms UnitaryQFT.Preprocessing.Wired.Order.queryCode
#print axioms UnitaryQFT.Preprocessing.Wired.Order.markAll
#print axioms UnitaryQFT.Preprocessing.Wired.Select.retrieve
#print axioms UnitaryQFT.Preprocessing.Wired.Select.requested
#print axioms UnitaryQFT.Preprocessing.Wired.Outer.parameters
#print axioms UnitaryQFT.Preprocessing.Wired.Outer.Parameters.generated
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.routed
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.machine
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.Machine.works
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.Machine.bound
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.Machine.forward
#print axioms UnitaryQFT.Preprocessing.Wired.Compact.Machine.reverse
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.witness
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.trials
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.candidate_size
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.precise
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.criteria
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.probe_out
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.single
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.chosen_fits
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.scan_bound
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.Settings.at_side
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.prepared
#print axioms UnitaryQFT.Preprocessing.Wired.SeedMaker.seed_tables
#print axioms UnitaryQFT.Preprocessing.Wired.Small.guess_exists
#print axioms UnitaryQFT.Preprocessing.Wired.Small.runSlice_cost
#print axioms UnitaryQFT.Preprocessing.Wired.Small.joint
#print axioms UnitaryQFT.Preprocessing.Wired.Small.sampler_exists
#print axioms UnitaryQFT.Preprocessing.Wired.Small.sampler_size
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.setup_exists
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.Setup.short_has
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.omitted_expand
#print axioms UnitaryQFT.Preprocessing.Wired.Series.Parts.accuracy
#print axioms UnitaryQFT.Preprocessing.Wired.Series.build_has
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.combined_size
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.candidate_guarantee
#print axioms UnitaryQFT.Preprocessing.Wired.Inner.smaller_seed
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.evaluate
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.average
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.bundle_has
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.pipeline_has
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.linear
#print axioms UnitaryQFT.Preprocessing.Wired.Payloads.certified
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.Route.conditional_mean
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.sampler
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.mean_adjust
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.setRows
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.choose
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.sample_le
#print axioms UnitaryQFT.Preprocessing.Wired.Pivots.op_bound
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.sampler_mean
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.Code.sampleKey
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.Code.accept_iff
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.Code.above
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.Code.few
#print axioms UnitaryQFT.Preprocessing.Wired.BitPlans.Code.gather
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.fixed
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.inputs_valid
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.phase_ideal
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.product_size
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.accuracy
#print axioms UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.calibrated
#print axioms UnitaryQFT.Preprocessing.Wired.Encoder.uniform
#print axioms UnitaryQFT.Preprocessing.Wired.Encoder.tower_prints
#print axioms UnitaryQFT.Preprocessing.Wired.Encoder.neighbor_eq
#print axioms UnitaryQFT.Preprocessing.Wired.Encoder.prepare_bound
#print axioms UnitaryQFT.Preprocessing.Wired.Plan.Computes.pair
#print axioms UnitaryQFT.Preprocessing.Wired.Plan.Computes.chain
#print axioms UnitaryQFT.Preprocessing.Wired.Plan.Computes.act
#print axioms UnitaryQFT.Preprocessing.Wired.Plan.Computes.use
#print axioms UnitaryQFT.Preprocessing.Wired.scatter_has
#print axioms UnitaryQFT.Preprocessing.Wired.distribute_has
#print axioms UnitaryQFT.Preprocessing.Wired.Net.Prints.link
#print axioms UnitaryQFT.Preprocessing.Wired.Net.Prints.split
#print axioms UnitaryQFT.Preprocessing.Wired.Net.Incidence.prints
#print axioms UnitaryQFT.Preprocessing.Wired.Net.inject_prints
#print axioms UnitaryQFT.Preprocessing.Wired.pool_diagonal
#print axioms UnitaryQFT.Preprocessing.Wired.pool_move
#print axioms UnitaryQFT.Preprocessing.Wired.layers_match
#print axioms UnitaryQFT.Preprocessing.Wired.layer_budget
#print axioms UnitaryQFT.Preprocessing.Wired.add_has
#print axioms UnitaryQFT.Preprocessing.Wired.add_size
#print axioms UnitaryQFT.Preprocessing.Wired.mean_has
#print axioms UnitaryQFT.Preprocessing.Wired.boost_has
#print axioms UnitaryQFT.Preprocessing.Wired.mark_has
#print axioms UnitaryQFT.Preprocessing.Wired.local_has
#print axioms UnitaryQFT.Preprocessing.Wired.match_table
#print axioms UnitaryQFT.Preprocessing.Wired.Has.seq
#print axioms UnitaryQFT.Preprocessing.Wired.Has.hide
#print axioms UnitaryQFT.Preprocessing.Wired.literal_has
#print axioms UnitaryQFT.Preprocessing.Wired.Has.adj
#print axioms UnitaryQFT.Preprocessing.Wired.Has.amplifyList
#print axioms UnitaryQFT.Preprocessing.Wired.Has.conditional
#print axioms UnitaryQFT.Preprocessing.Bootstrap.total
#print axioms UnitaryQFT.Preprocessing.Bootstrap.criteria
#print axioms UnitaryQFT.Preprocessing.Bootstrap.probe_out
#print axioms UnitaryQFT.Preprocessing.Bootstrap.search_le
#print axioms UnitaryQFT.Preprocessing.Bootstrap.fourier
#print axioms UnitaryQFT.Preprocessing.Bootstrap.from_product
#print axioms UnitaryQFT.Preprocessing.Graph.Program.graph_eq
#print axioms UnitaryQFT.Preprocessing.Graph.Program.select_eq
#print axioms UnitaryQFT.Preprocessing.Graph.Program.rectangle_sizes
#print axioms UnitaryQFT.Preprocessing.Graph.Program.work_le
#print axioms UnitaryQFT.Preprocessing.Graph.Program.read_eq
#print axioms UnitaryQFT.Preprocessing.Graph.Program.compiled
#print axioms UnitaryQFT.Preprocessing.Amplifier.cut
#print axioms UnitaryQFT.Preprocessing.Amplifier.step_bound
#print axioms UnitaryQFT.Preprocessing.Amplifier.compareMatrix
#print axioms UnitaryQFT.Preprocessing.Amplifier.triple_spec
#print axioms UnitaryQFT.Preprocessing.Amplifier.scaled_block
#print axioms UnitaryQFT.Preprocessing.Amplifier.finish_spec
#print axioms UnitaryQFT.Preprocessing.Amplifier.work_bound
#print axioms UnitaryQFT.Preprocessing.Amplifier.Prepared.generate_correct
#print axioms UnitaryQFT.Preprocessing.Amplifier.sufficiently_large
#print axioms UnitaryQFT.Preprocessing.Binary.readStream_eq
#print axioms UnitaryQFT.Preprocessing.Listing.emit_correct
#print axioms UnitaryQFT.Preprocessing.Listing.Control.withControl_spec
#print axioms UnitaryQFT.Preprocessing.Listing.guarantees
#print axioms UnitaryQFT.Preprocessing.Listing.work_bound
#print axioms UnitaryQFT.Preprocessing.Listing.reduce
#print axioms UnitaryQFT.Preprocessing.Listing.assembled
#print axioms UnitaryQFT.Preprocessing.Fast.arithmetic
#print axioms UnitaryQFT.Preprocessing.Fast.run_correct
#print axioms UnitaryQFT.Preprocessing.Fast.multiply_budget
#print axioms UnitaryQFT.Preprocessing.Fast.sqrt_correct
#print axioms UnitaryQFT.Preprocessing.Fast.Newton.corrected_eq
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.from_lists
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.available
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.inverse_error
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.budget
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.normalized
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.table_correct
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.long_error
#print axioms UnitaryQFT.Preprocessing.Calibration.Recenter.long_cost
#print axioms UnitaryQFT.Preprocessing.Calibration.joint
#print axioms UnitaryQFT.Preprocessing.Calibration.table_generation
#print axioms UnitaryQFT.Preprocessing.Calibration.Local.Valid.product
#print axioms UnitaryQFT.Preprocessing.Calibration.Fourier.complete
#print axioms UnitaryQFT.Preprocessing.Calibration.Fourier.plan_budget
#print axioms UnitaryQFT.Preprocessing.Calibration.Fourier.plan_eq
#print axioms UnitaryQFT.Preprocessing.Calibration.Fourier.cube_width
#print axioms UnitaryQFT.Preprocessing.Calibration.Small.operands
#print axioms UnitaryQFT.Preprocessing.Calibration.Small.pass_width
#print axioms UnitaryQFT.Preprocessing.Calibration.Root.accuracy
#print axioms UnitaryQFT.Preprocessing.Calibration.selected_local
#print axioms UnitaryQFT.Preprocessing.Calibration.Ready.bits
#print axioms UnitaryQFT.Preprocessing.Translate.send_eq
#print axioms UnitaryQFT.Preprocessing.Translate.send_cost
#print axioms UnitaryQFT.Preprocessing.Translate.Window.cost
#print axioms UnitaryQFT.Preprocessing.Translate.Overlap.bound
#print axioms UnitaryQFT.Product.Cyclic.Fixed.linear_trials
#print axioms UnitaryQFT.Product.Cyclic.Fixed.product_of_local
#print axioms UnitaryQFT.Product.Cyclic.Fixed.bounds_of_local

-- Both transforms must follow from the two local phase estimates alone.
open UnitaryQFT Product.Cyclic.Fixed in
example (h : LocalPhases) : CircuitBounds := bounds_of_local h

-- Require the closed statements as well as the intermediate reductions.
open UnitaryQFT in
example : CircuitBounds := circuit_bounds

open UnitaryQFT in
example : ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    Both n ε (C * (n + ⌈Real.logb 2 (1/ε)⌉₊))
      (C * (⌈Real.logb 2 (1/ε)⌉₊ + Nat.clog 2 (2*n))) := linear_gate_bound

open UnitaryQFT in
example : ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (C*n) (C*n) := by
  obtain ⟨C,h⟩ := optimal_exponential
  exact ⟨C,fun n hn => (h n hn).1⟩

open UnitaryQFT UnitaryQFT.Preprocessing UnitaryQFT.Preprocessing.Generate LinearQFT in
example :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ m : ℕ, ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      aux n m ≤ C * (m + Nat.clog 2 (2*n)) ∧
      (plain n m).length ≤ C*(n+m) ∧ (controlled n m).length ≤ C*(n+m) ∧
      Meets (plain n m) (plainWires n) (qft n) ε ∧
      Meets (controlled n m) (controlledWires n) (ctrl (qft n)) ε :=
  Generate.uniform

-- The lower bound also covers protocols with unbounded stopping times.
open UnitaryQFT LinearQFT in
open scoped ENNReal in
example {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) (he : ε < 1)
    {ι : Type} (P : TCount.Protocol n ι)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) :
    (↑(n + ⌈Real.logb 2 (1/ε)⌉₊ : ℕ) : ℝ≥0∞) ≤ TCount.constant * P.expected ∧
    P.expected ≤ P.worst := by
  obtain ⟨_,h⟩ := optimal_adaptive_T
  exact (h n hn ε hε he).2.2 ι P hd
