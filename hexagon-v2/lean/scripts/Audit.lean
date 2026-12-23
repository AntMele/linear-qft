import HexagonV2
import Lean.Util.CollectAxioms

/-!
Check every project declaration, including private helpers in the
transitive imports. Only Lean's standard foundational axioms may occur.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut files := 0
  let mut localFiles := 0
  let mut state : CollectAxioms.State := {}
  for mod in env.header.moduleNames do
    if (`HexagonV2).isPrefixOf mod || (`UnitaryQFT).isPrefixOf mod ||
        (`LinearQFT).isPrefixOf mod then
      files := files + 1
      if (`HexagonV2).isPrefixOf mod then localFiles := localFiles + 1
      let some i := env.getModuleIdx? mod | throwError "Module missing: {mod}"
      for decl in env.header.moduleData[i.toNat]!.constants do
        let (_, newState) := ((CollectAxioms.collect decl.name).run env).run state
        state := newState
        count := count + 1
  unless localFiles > 1 do throwError "No proof modules imported"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Unexpected axiom: {ax}"
  logInfo m!"Checked {count} declarations in {files} modules ({localFiles} in HexagonV2)."
  logInfo m!"Axioms: {state.axioms}"

#print axioms HexagonV2.gate_count
#print axioms HexagonV2.serial_generator
#print axioms HexagonV2.exponential_accuracy
#print axioms HexagonV2.expected_T
#print axioms HexagonV2.arbitrary_lower
#print axioms HexagonV2.continuous_lower
#print axioms HexagonV2.ordinary_depth
#print axioms HexagonV2.controlled_depth
#print axioms HexagonV2.Overlap.input
#print axioms HexagonV2.Overlap.output
#print axioms HexagonV2.Overlap.phase_identity
#print axioms HexagonV2.Overlap.corrected_entry
#print axioms HexagonV2.Overlap.loss_bound
#print axioms HexagonV2.Overlap.erase_target
#print axioms HexagonV2.Correction.generator
#print axioms HexagonV2.Correction.polynomial_error
#print axioms HexagonV2.Correction.onePass_block
#print axioms HexagonV2.Correction.accuracy
#print axioms HexagonV2.Correction.overlapping_accuracy
#print axioms HexagonV2.Checks.exponential_checks
#print axioms HexagonV2.Checks.compare_entries
#print axioms HexagonV2.Checks.diagonal_check
#print axioms HexagonV2.Checks.check_family
#print axioms HexagonV2.Checks.implemented_checks
#print axioms HexagonV2.Twice.first_check
#print axioms HexagonV2.Twice.average_overlap
#print axioms HexagonV2.Twice.second_check
#print axioms HexagonV2.Twice.batch_scalar
#print axioms HexagonV2.Twice.phase_joint
#print axioms HexagonV2.Twice.batch_phases
#print axioms HexagonV2.Erase.erasure_entry
#print axioms HexagonV2.Erase.shifted_block
#print axioms HexagonV2.Erase.average_hit
#print axioms HexagonV2.Erase.replace_phases
#print axioms HexagonV2.Erase.batch_QFT
#print axioms HexagonV2.Erase.complete
#print axioms HexagonV2.Erase.short_transforms
#print axioms HexagonV2.Plug.factor
#print axioms HexagonV2.Plug.pass_correct
#print axioms HexagonV2.Plug.batch_overlap
#print axioms HexagonV2.Schedule.merge
#print axioms HexagonV2.Schedule.array
#print axioms HexagonV2.Schedule.scheduled_seeds
#print axioms HexagonV2.Network.staged_encoder
#print axioms HexagonV2.Network.Certificate.both
#print axioms HexagonV2.Physical.Builds.list
#print axioms HexagonV2.Physical.Builds.tensor
#print axioms HexagonV2.Physical.Builds.rows
#print axioms HexagonV2.Physical.Pick.moves
#print axioms HexagonV2.Physical.Computes.seq
#print axioms HexagonV2.Physical.Computes.clean
#print axioms HexagonV2.Physical.Computes.asMove
#print axioms HexagonV2.Physical.table_budget
#print axioms HexagonV2.Physical.Pick.cells
#print axioms HexagonV2.Arithmetic.compress_value
#print axioms HexagonV2.Arithmetic.compile
#print axioms HexagonV2.Arithmetic.encoder_budget
#print axioms HexagonV2.Arithmetic.plus_total
#print axioms HexagonV2.Arithmetic.tree
#print axioms HexagonV2.Arithmetic.threshold_cost
#print axioms HexagonV2.Arithmetic.unequal_cost
#print axioms HexagonV2.Physical.Computes.act
#print axioms HexagonV2.Arithmetic.kick_cost
#print axioms HexagonV2.CheckCost.measured
#print axioms HexagonV2.CheckCost.coherent_budget
#print axioms HexagonV2.Arithmetic.comparison_cost
#print axioms HexagonV2.Arithmetic.ge_cost
#print axioms HexagonV2.Boost.transport
#print axioms HexagonV2.Boost.normalize
#print axioms HexagonV2.Erase.erasure_entry
#print axioms HexagonV2.PassCost.batchPhase_cost
#print axioms HexagonV2.PassCost.product_phases
#print axioms HexagonV2.PerWord.gamma_power
#print axioms HexagonV2.PerWord.reading_block
#print axioms HexagonV2.Words.erasure
#print axioms HexagonV2.Words.group_block
#print axioms HexagonV2.Words.whole_list
#print axioms HexagonV2.Words.short_batches
#print axioms HexagonV2.Physical.Approx.printed
#print axioms HexagonV2.Words.printed_batches
#print axioms HexagonV2.Scan.cost
#print axioms HexagonV2.Scan.inplace
#print axioms HexagonV2.Arrange.undo
#print axioms HexagonV2.Arrange.input_move
#print axioms HexagonV2.Arrange.split_carry
#print axioms HexagonV2.Arrange.output_move
#print axioms HexagonV2.Arrange.overlap_layer
#print axioms HexagonV2.Physical.Builds.dilate
#print axioms HexagonV2.Physical.Builds.normalize
#print axioms HexagonV2.Frame.window_bank
#print axioms HexagonV2.Frame.restricted_layer
#print axioms HexagonV2.Frame.remove_offsets
#print axioms HexagonV2.Frame.one_block
#print axioms HexagonV2.Frame.all_widths
#print axioms HexagonV2.Frame.plain_lists
#print axioms HexagonV2.Frame.successive
#print axioms HexagonV2.Switch.run_control
#print axioms HexagonV2.Switch.block_control
#print axioms HexagonV2.Switch.control
#print axioms HexagonV2.Switch.controlled_lists
#print axioms HexagonV2.Switch.both
#print axioms HexagonV2.Mean.single_call
#print axioms HexagonV2.Mean.operator_error
#print axioms HexagonV2.Mean.restoration
#print axioms HexagonV2.Mean.Diag.flag
#print axioms HexagonV2.Mean.paired_error
#print axioms HexagonV2.Mean.sufficient
#print axioms HexagonV2.Arithmetic.total_cost
#print axioms HexagonV2.Marks.tree
#print axioms HexagonV2.Marks.partition
#print axioms HexagonV2.Factorial.manuscript
#print axioms HexagonV2.Factorial.error
#print axioms HexagonV2.Factorial.local_cost
#print axioms HexagonV2.Factorial.link_cost
#print axioms HexagonV2.Lookup.sorting
#print axioms HexagonV2.Factorial.avg_ok
#print axioms HexagonV2.Factorial.checker
#print axioms HexagonV2.Expansion.approximates
#print axioms HexagonV2.Expansion.contribution_avg
#print axioms HexagonV2.Degrees.sampler
#print axioms HexagonV2.Transport.family
#print axioms HexagonV2.Transport.batch_cost
#print axioms HexagonV2.Ports.available
#print axioms HexagonV2.Pay.approve_cost
#print axioms HexagonV2.Pay.error
#print axioms HexagonV2.Atoms.family
#print axioms HexagonV2.Ports.weight_lower
#print axioms HexagonV2.Lookup.batch_reading
#print axioms HexagonV2.Ports.banks
#print axioms HexagonV2.Ports.payload_cost
#print axioms HexagonV2.Ports.heads_cost
#print axioms HexagonV2.Ports.table_price
#print axioms HexagonV2.Ports.over_limit
#print axioms HexagonV2.Ports.reads_table
#print axioms HexagonV2.Ports.Setup.represents
#print axioms HexagonV2.Ports.Setup.enough
#print axioms HexagonV2.Ports.size
#print axioms HexagonV2.Ports.correction
#print axioms HexagonV2.Ports.restores
#print axioms HexagonV2.constructions
#print axioms HexagonV2.optimal_qft
#print axioms HexagonV2.optimal_resources
#print axioms HexagonV2.SimultaneousBounds.compare
#print axioms HexagonV2.dyadic_resources
#print axioms HexagonV2.gate_count_and_depth
#print axioms HexagonV2.real_minima
#print axioms HexagonV2.Printing.roundtrip
#print axioms HexagonV2.binary_lists
#print axioms HexagonV2.Scheduled.capacity
#print axioms HexagonV2.Printing.competing
#print axioms HexagonV2.Printing.optimal_output
#print axioms HexagonV2.Uniform.verified
#print axioms HexagonV2.Uniform.optimal
#print axioms HexagonV2.Uniform.read_all
#print axioms HexagonV2.Uniform.output
#print axioms HexagonV2.continuous_optimal
#print axioms HexagonV2.Continuous.embed_injective
#print axioms HexagonV2.Continuous.embed_matrix
#print axioms HexagonV2.Continuous.Bounds.compare_free
#print axioms HexagonV2.Continuous.free_depth
#print axioms HexagonV2.Calibration.threshold_valid
#print axioms HexagonV2.Calibration.Valid.normalized_joint
#print axioms HexagonV2.Calibration.Valid.one_block
#print axioms HexagonV2.Calibration.cutoff_eq
#print axioms HexagonV2.Calibration.twice
#print axioms HexagonV2.Calibration.reader
#print axioms HexagonV2.Calibration.perWord
#print axioms HexagonV2.Calibration.overlapFrame
#print axioms HexagonV2.Calibration.roundedBatch_correct
#print axioms HexagonV2.Calibration.windows_error
#print axioms HexagonV2.Calibration.Tower.ratioRun_out
#print axioms HexagonV2.Calibration.Tower.ratioRun_safe
#print axioms HexagonV2.WordSeeds.word_tests
#print axioms HexagonV2.WordSeeds.Settings.selected
#print axioms HexagonV2.WordSeeds.Settings.candidates_count
#print axioms HexagonV2.WordSeeds.Settings.candidates_size
#print axioms HexagonV2.WordSeeds.Settings.reader_count
#print axioms HexagonV2.WordSeeds.Settings.charge_bound
#print axioms HexagonV2.WordSeeds.calibration_bound
