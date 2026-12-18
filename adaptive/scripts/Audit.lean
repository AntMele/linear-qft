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

#print axioms LinearQFT.adaptive_lower_bound
#print axioms LinearQFT.Blocks.Layout.target
#print axioms LinearQFT.Meter.adaptive_eq
#print axioms LinearQFT.Inject.coupling_branch
#print axioms LinearQFT.Inject.block_branch
#print axioms LinearQFT.Blocks.Layout.ideal_diamond
#print axioms LinearQFT.Blocks.Layout.consume_tp
#print axioms LinearQFT.Resource.twirl_eq
#print axioms LinearQFT.Resource.finite_difference_energy
#print axioms LinearQFT.Resource.transition_bound
#print axioms LinearQFT.Law.chernoff
#print axioms LinearQFT.Resource.transition_tail
#print axioms LinearQFT.Resource.bad_probability
#print axioms LinearQFT.Decoder.Graph.binary_worst_case
#print axioms LinearQFT.Decoder.Graph.stream_bounds
#print axioms LinearQFT.Decoder.Code.recover
#print axioms LinearQFT.Decoder.Family.code
#print axioms LinearQFT.Factory.interact_labels
#print axioms LinearQFT.Factory.inspect_support
#print axioms LinearQFT.Factory.correcting_tp
#print axioms LinearQFT.Factory.ideal_correction
#print axioms LinearQFT.Factory.batch_ensemble
#print axioms LinearQFT.Factory.ideal_round
#print axioms LinearQFT.Factory.round_error
#print axioms LinearQFT.Slot.feed_clean
#print axioms LinearQFT.Factory.first_error
#print axioms LinearQFT.Factory.run_tp
#print axioms LinearQFT.Factory.interleaved_error
#print axioms LinearQFT.Inject.blockSlot_supplied
#print axioms LinearQFT.Blocks.Layout.finish_exact
#print axioms LinearQFT.Factory.rounds_cost
#print axioms LinearQFT.Factory.Setup.budget
#print axioms LinearQFT.Factory.Setup.execute_error
#print axioms LinearQFT.finite_accuracy
#print axioms LinearQFT.Factory.joint_preparation
#print axioms LinearQFT.Circuit.Wiring.positions
#print axioms LinearQFT.Circuit.Gates.iso
#print axioms LinearQFT.Circuit.Gates.adjoint
#print axioms LinearQFT.Circuit.controlled
#print axioms LinearQFT.Circuit.toffoli
#print axioms LinearQFT.Circuit.add_cost
#print axioms LinearQFT.Circuit.sub_cost
#print axioms LinearQFT.Circuit.projected_add
#print axioms LinearQFT.Circuit.projected_phase
#print axioms LinearQFT.Circuit.raw_cost
#print axioms LinearQFT.Circuit.fresh_cost
#print axioms LinearQFT.Circuit.output_cost
#print axioms LinearQFT.Circuit.network_cost
#print axioms LinearQFT.Circuit.interaction_cost
#print axioms LinearQFT.Circuit.correction_cost
#print axioms LinearQFT.Circuit.Readout.gram
#print axioms LinearQFT.Circuit.fourierRead
#print axioms LinearQFT.Circuit.Program.tp
#print axioms LinearQFT.Circuit.Program.fits
#print axioms LinearQFT.Circuit.correcting_cost
#print axioms LinearQFT.Circuit.round_program
#print axioms LinearQFT.Circuit.execute_program
#print axioms LinearQFT.Circuit.preparation_program
#print axioms LinearQFT.Circuit.finite_quantum
#print axioms LinearQFT.bits_bigO
#print axioms LinearQFT.bits_pow_eventually
#print axioms LinearQFT.Scaling.width_bound
#print axioms LinearQFT.Scaling.batch_bound
#print axioms LinearQFT.Scaling.scaled_program
#print axioms LinearQFT.inverse_polynomial
#print axioms LinearQFT.quantum_inverse_polynomial
#print axioms LinearQFT.DecodeRAM.binary_spec
#print axioms LinearQFT.DecodeRAM.stream_spec
#print axioms LinearQFT.DecodeRAM.decoder_spec
#print axioms LinearQFT.DecodeRAM.decoder_ops
#print axioms LinearQFT.DecodeRAM.recovery_with_cost
#print axioms LinearQFT.DecodeRAM.estimate_with_cost
#print axioms LinearQFT.DecodeRAM.build_spec
#print axioms LinearQFT.DecodeRAM.build_time
#print axioms LinearQFT.DecodeRAM.listing_spec
#print axioms LinearQFT.DecodeRAM.listing_time
#print axioms LinearQFT.Decoder.Explicit.find_correct
#print axioms LinearQFT.Decoder.Explicit.tables_correct
#print axioms LinearQFT.Decoder.Explicit.graph_time
#print axioms LinearQFT.modular_recovery
#print axioms LinearQFT.batch_agrees
#print axioms LinearQFT.factory_time
#print axioms LinearQFT.Scaling.decoding_time
#print axioms LinearQFT.Uniform.partition_count
#print axioms LinearQFT.Uniform.scheduled_accuracy
#print axioms LinearQFT.Uniform.scheduled_program
#print axioms LinearQFT.Uniform.actual_decoder
#print axioms LinearQFT.Uniform.integer_bounds
#print axioms LinearQFT.Circuit.Program.swap_read
#print axioms LinearQFT.Assembly.Emit.fits
#print axioms LinearQFT.Assembly.toff_correct
#print axioms LinearQFT.Assembly.add_correct
#print axioms LinearQFT.Assembly.sub_correct
#print axioms LinearQFT.Assembly.listing_correct
#print axioms LinearQFT.Assembly.fresh_correct
#print axioms LinearQFT.Assembly.phases_exact
#print axioms LinearQFT.Assembly.shift_numerator
#print axioms LinearQFT.Assembly.Exec.safe
#print axioms LinearQFT.Assembly.check_correct
#print axioms LinearQFT.Assembly.round_correct
#print axioms LinearQFT.Assembly.pool_card
#print axioms LinearQFT.Assembly.block_correct
#print axioms LinearQFT.Assembly.run_correct
#print axioms LinearQFT.Assembly.run_budget
#print axioms LinearQFT.Assembly.routing_correct
#print axioms LinearQFT.Assembly.assembled
#print axioms LinearQFT.Assembly.encoded_schedule
#print axioms LinearQFT.Control.Term.bound
#print axioms LinearQFT.Control.Writes.adder
#print axioms LinearQFT.Control.Writes.fresh
#print axioms LinearQFT.Control.Writes.pass
#print axioms LinearQFT.Control.unpack_pack
#print axioms LinearQFT.Control.Queries.check
#print axioms LinearQFT.Control.shiftAdd_final
#print axioms LinearQFT.Control.Drives.sense
#print axioms LinearQFT.Control.Drives.decode
#print axioms LinearQFT.Control.RoundArgs.round
#print axioms LinearQFT.Control.Drives.transform
#print axioms LinearQFT.Control.Drives.feed
#print axioms LinearQFT.Control.RoundArgs.full
#print axioms LinearQFT.Control.cost
#print axioms LinearQFT.Control.Plan.drive
#print axioms LinearQFT.Control.generate
#print axioms LinearQFT.Control.Script.causal
#print axioms LinearQFT.Control.no_extra_branches
#print axioms LinearQFT.implements_schedule
#print axioms LinearQFT.upper_bound
#print axioms LinearQFT.lower_bound
#print axioms LinearQFT.optimal_regime
#print axioms LinearQFT.optimal_approximate_qft
#print axioms LinearQFT.Physical.lower
#print axioms LinearQFT.Compact.pass_storage
#print axioms LinearQFT.Compact.packed_eq
#print axioms LinearQFT.Compact.storage_bits
#print axioms LinearQFT.Compact.work_bound
#print axioms LinearQFT.modular_recovery_with_space
#print axioms LinearQFT.DecodeRAM.compactCompute_eq
#print axioms LinearQFT.Control.Script.decoder_storage
#print axioms LinearQFT.Control.Script.frame_bound
#print axioms LinearQFT.Control.finite_stack
#print axioms LinearQFT.Control.Header.graph_storage
#print axioms LinearQFT.Control.Controller.bounded
#print axioms LinearQFT.AccuracyBounds.arbitrary_accuracy_real
#print axioms LinearQFT.AccuracyBounds.example_linear
#print axioms LinearQFT.choi_preparation
#print axioms LinearQFT.Blocks.Layout.implementation
#print axioms LinearQFT.Blocks.Layout.implementation_at_accuracy
#print axioms LinearQFT.replacement_statistics
#print axioms LinearQFT.Density.statistics
#print axioms LinearQFT.resource_error
#print axioms LinearQFT.Compiler.Valid.bind
#print axioms LinearQFT.Compiler.Rotations.program
#print axioms LinearQFT.Compiler.of_gates
#print axioms LinearQFT.Compiler.Phases.step
#print axioms LinearQFT.Compiler.all_rotations
#print axioms LinearQFT.Expanders.poincare
#print axioms LinearQFT.Expanders.contract
#print axioms LinearQFT.Expanders.Local.enough
#print axioms LinearQFT.Expanders.Seed.reach_lower
#print axioms LinearQFT.Expanders.Seed.family
#print axioms LinearQFT.Expanders.lossless
#print axioms LinearQFT.quantum_unconditional
#print axioms LinearQFT.recovery_unconditional
#print axioms LinearQFT.Compiler.Valid.compile
#print axioms LinearQFT.Compiler.prepare_cat
#print axioms LinearQFT.Compiler.Phases.prepare
#print axioms LinearQFT.Compiler.compile
#print axioms LinearQFT.Compiler.linear
#print axioms LinearQFT.compile_schedule
#print axioms LinearQFT.clifford_t_qft
#print axioms LinearQFT.BitCode.Counter.correct
#print axioms LinearQFT.BitCode.Lookup.query
#print axioms LinearQFT.BitCode.asked
#print axioms LinearQFT.BitCode.explicit
#print axioms LinearQFT.BitCode.construction
#print axioms LinearQFT.uniform_factory
#print axioms LinearQFT.Hardware.emit
#print axioms LinearQFT.Hardware.sample
#print axioms LinearQFT.Hardware.places
#print axioms LinearQFT.Hardware.restore
#print axioms LinearQFT.Hardware.addressed
#print axioms LinearQFT.addressed_clifford_t_qft
