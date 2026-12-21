import Lean.Replay

/-!
Recheck the project declarations with Lean's kernel in an environment
containing only the external imports. Audit.lean independently checks
the transitive axiom dependencies of every entry in every module.
-/

open Lean

private def project (n : Name) : Bool :=
  (`LinearQFT).isPrefixOf n || (`UnitaryQFT).isPrefixOf n

private def externalImports (src : Environment) : IO (Array Import) := do
  let mut names : NameSet := {}
  for mod in src.header.moduleNames do
    if !project mod then continue
    let some i := src.getModuleIdx? mod | throw <| IO.userError s!"Module missing: {mod}"
    for imp in src.header.moduleData[i.toNat]!.imports do
      if !project imp.module then names := names.insert imp.module
  let mut deps := #[]
  for mod in names do deps := deps.push ({module := mod} : Import)
  return deps

/-- Two modules can independently request the same generated theorem,
such as an equation lemma. Check that their statements and proofs agree. -/
private def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo h, .thmInfo k =>
    h.levelParams == k.levelParams && h.type == k.type && h.value == k.value
  | _, _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `UnitaryQFT}] {}
  let base ← importModules (← externalImports src) {}
  for mod in base.header.moduleNames do
    if project mod then throw <| IO.userError s!"Unexpected import: {mod}"
  let mut checked := base
  let mut total := 0
  let mut generated := 0
  let mut repeated := 0
  let mut modules := 0
  for mod in src.header.moduleNames do
    if !project mod then continue
    modules := modules + 1
    let some i := src.getModuleIdx? mod | throw <| IO.userError s!"Module missing: {mod}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in src.header.moduleData[i.toNat]!.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom: {ci.name}"
      -- Lean also generates an executable counterpart of a recursive
      -- definition. Only the logical definition is used in proofs.
      if ci.isPartial && ci.name == ci.name.getPrefix ++ `_unsafe_rec then
        generated := generated + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unexpected nonlogical declaration: {ci.name}"
      if let some old := checked.toKernelEnv.find? ci.name then
        if base.contains ci.name || !sameTheorem ci old then
          throw <| IO.userError s!"Incompatible duplicate declaration: {ci.name}"
        repeated := repeated + 1
        continue
      if batch.contains ci.name then throw <| IO.userError s!"Duplicate in {mod}: {ci.name}"
      batch := batch.insert ci.name ci
    let verified ← checked.replay batch
    for (n, _) in batch do
      unless (verified.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing after replay: {n}"
    -- Preserve the checked kernel environment and start a fresh private
    -- name index for the next file, just as when importing a module.
    checked := Environment.ofKernelEnv verified.toKernelEnv
    total := total + batch.size
  for n in [`UnitaryQFT.gate_lower, `UnitaryQFT.upper_of_layers,
            `UnitaryQFT.Batch.product_phase_bound, `UnitaryQFT.word_averaging,
            `UnitaryQFT.controlled_gate_lower, `UnitaryQFT.Dyadic.ideal_arbitrary,
            `UnitaryQFT.Dyadic.finite_upper, `UnitaryQFT.Dyadic.finite_exponential,
            `UnitaryQFT.circuit_bounds_of_subwords, `UnitaryQFT.Dyadic.conditional_circuit_bounds,
            `UnitaryQFT.Voting.physical_encoder, `UnitaryQFT.Voting.estimates,
            `UnitaryQFT.overlap_of_erasure, `UnitaryQFT.circuit_bounds_of_erasure,
            `UnitaryQFT.Twirl.erase_label, `UnitaryQFT.circuit_bounds_of_readout,
            `UnitaryQFT.Voting.physical_direct, `UnitaryQFT.Readout.scan_cost_tight,
            `UnitaryQFT.Readout.error_identity, `UnitaryQFT.Readout.inverse_layer,
            `UnitaryQFT.Readout.direct_erasure, `UnitaryQFT.Product.Trial.compile,
            `UnitaryQFT.circuit_bounds_of_groups, `UnitaryQFT.circuit_bounds_of_trials,
            `UnitaryQFT.Readout.physical_lift, `UnitaryQFT.Readout.physical_erasure,
            `UnitaryQFT.Voting.Partitions.Passes.total, `UnitaryQFT.circuit_bounds_of_passes,
            `UnitaryQFT.Product.schoolbook_space, `UnitaryQFT.FiniteWidth.of_product,
            `UnitaryQFT.FiniteWidth.finite_upper, `UnitaryQFT.FiniteWidth.finite_exponential,
            `UnitaryQFT.FiniteWidth.space_upper, `UnitaryQFT.FiniteWidth.space_exponential,
            `UnitaryQFT.Readout.groups,
            `UnitaryQFT.Voting.physical_linear,
            `UnitaryQFT.Readout.linear_physical,
            `UnitaryQFT.circuit_bounds_of_product,
            `UnitaryQFT.circuit_bounds_of_cyclic,
            `UnitaryQFT.Product.Cyclic.recursive_trial,
            `UnitaryQFT.Arithmetic.karatsuba,
            `UnitaryQFT.Arithmetic.product,
            `UnitaryQFT.FiniteWidth.subquadratic,
            `UnitaryQFT.FiniteWidth.subquadratic_exponential,
            `UnitaryQFT.Product.Cyclic.Sample.screens_sparse,
            `UnitaryQFT.Product.Cyclic.Sample.wired_trial,
            `UnitaryQFT.Product.Cyclic.Modular.flat_address,
            `UnitaryQFT.Product.Cyclic.Modular.addition_gates,
            `UnitaryQFT.Product.Mask.translate_gates,
            `UnitaryQFT.Product.Mask.joint_constants,
            `UnitaryQFT.Product.Residual.mask_bounds,
            `UnitaryQFT.Product.Residual.second_tails,
            `UnitaryQFT.Product.Residual.combine,
            `UnitaryQFT.Product.Cyclic.Sample.screen_bits,
            `UnitaryQFT.Product.Cyclic.Sample.rectangular_shifts,
            `UnitaryQFT.Seed.padded_common,
            `UnitaryQFT.Seed.voting_family,
            `UnitaryQFT.Product.Residual.physical_mask,
            `UnitaryQFT.Encoding.population,
            `UnitaryQFT.Seed.reject_eq,
            `UnitaryQFT.Seed.reject_gates,
            `Cslib.Ramanujan.exists_bipartite_ramanujan_family,
            `UnitaryQFT.Product.Cyclic.Base.graph_family,
            `UnitaryQFT.Product.Cyclic.Base.GraphFamily.matchings,
            `UnitaryQFT.Product.Cyclic.Converse.energy,
            `UnitaryQFT.Product.Cyclic.Converse.complex_energy,
            `UnitaryQFT.Product.Cyclic.FixedLift.graph_exists,
            `UnitaryQFT.Product.Cyclic.FixedLift.dyadic_tests,
            `UnitaryQFT.Product.Cyclic.Fixed.wired_trial,
            `UnitaryQFT.Product.Cyclic.Fixed.eventual_dyadic_sizes,
            `UnitaryQFT.Product.Cyclic.Fixed.chunk_wiring,
            `UnitaryQFT.Product.Cyclic.Fixed.screen_bits,
            `UnitaryQFT.Product.Cyclic.Fixed.fixed_rate,
            `UnitaryQFT.Product.Cyclic.Fixed.assemble,
            `UnitaryQFT.Preprocessing.simulation_cost,
            `UnitaryQFT.Preprocessing.Table.short_tables,
            `UnitaryQFT.Preprocessing.listing_cost,
            `UnitaryQFT.Preprocessing.polynomial_listing,
            `UnitaryQFT.Preprocessing.exponential_listing,
            `UnitaryQFT.Product.Transfer.slice_formula,
            `UnitaryQFT.Product.Transfer.positive_residual,
            `UnitaryQFT.Product.Transfer.perturbed_spectral,
            `UnitaryQFT.Product.Transfer.mixed_close,
            `UnitaryQFT.Product.Represent.transfer,
            `UnitaryQFT.Product.Represent.mask_approx,
            `UnitaryQFT.Product.Represent.unshifted,
            `UnitaryQFT.Product.Represent.both_cost,
            `UnitaryQFT.Product.Represent.both_stable,
            `UnitaryQFT.Product.Represent.masked_from_transcripts,
            `UnitaryQFT.Product.Transfer.masked_second,
            `UnitaryQFT.Product.Cyclic.Fixed.paper_sizes,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.listed_accurate,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.truncation,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.finite_sampler,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.Sampler.select,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.amplify_half,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.of_selection,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.finite_correction,
            `UnitaryQFT.Product.Cyclic.Fixed.MaskInput.correlate,
            `UnitaryQFT.Product.Cyclic.Fixed.TranscriptMask.dyadic,
            `UnitaryQFT.Product.Cyclic.Fixed.from_correlation,
            `UnitaryQFT.Product.Cyclic.Fixed.transcript,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.readAt_linear,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.digit_bound,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.trial_error,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.send_encodes,
            `UnitaryQFT.Product.Cyclic.Fixed.Tiny.send_cost,
            `UnitaryQFT.Product.Cyclic.Fixed.linear_selection,
            `UnitaryQFT.Product.Cyclic.Fixed.local_phases,
            `UnitaryQFT.Product.Cyclic.Fixed.product_linear,
            `UnitaryQFT.circuit_bounds,
            `UnitaryQFT.linear_gate_bound,
            `UnitaryQFT.either_lower,
            `UnitaryQFT.optimal_exponential,
            `UnitaryQFT.optimal_rate,
            `UnitaryQFT.Preprocessing.gate_list_with,
            `UnitaryQFT.Preprocessing.realize_list,
            `UnitaryQFT.Preprocessing.run_iso,
            `UnitaryQFT.Preprocessing.Binary.decode_write,
            `UnitaryQFT.Preprocessing.Binary.backwards_correct,
            `UnitaryQFT.Preprocessing.Emit.bound,
            `UnitaryQFT.Preprocessing.Emit.first_halt,
            `UnitaryQFT.Preprocessing.Rad.nonneg_iff,
            `UnitaryQFT.Preprocessing.exactQft_val,
            `UnitaryQFT.Preprocessing.exactRun_val,
            `UnitaryQFT.Preprocessing.test_iff,
            `UnitaryQFT.Preprocessing.normTest_sound,
            `UnitaryQFT.Preprocessing.normTest_complete,
            `UnitaryQFT.Preprocessing.TargetData.Valid.complete_search,
            `UnitaryQFT.Preprocessing.TargetData.Valid.sound,
            `UnitaryQFT.Preprocessing.Generate.bounded,
            `UnitaryQFT.Preprocessing.Generate.correct,
            `UnitaryQFT.Preprocessing.discard_load,
            `UnitaryQFT.Preprocessing.Generate.uniform,
            `UnitaryQFT.Preprocessing.Generate.arbitrary,
            `UnitaryQFT.Preprocessing.Generate.streams,
            `UnitaryQFT.Preprocessing.Generate.serialize,
            `UnitaryQFT.Preprocessing.Seed.correct,
            `UnitaryQFT.Preprocessing.Seed.word_tables,
            `UnitaryQFT.Preprocessing.Exact.Run.simulate,
            `UnitaryQFT.Preprocessing.Search.beyond_seed,
            `UnitaryQFT.Preprocessing.Search.beyond_quasilinear,
            `UnitaryQFT.Preprocessing.Seed.selected_word_tables,
            `UnitaryQFT.Preprocessing.Seed.checkDiagonal_iff,
            `UnitaryQFT.Preprocessing.Graph.network_correct,
            `UnitaryQFT.Preprocessing.Graph.bound_seed,
            `UnitaryQFT.Preprocessing.Graph.seed_search,
            `UnitaryQFT.Preprocessing.OnWires.backward,
            `UnitaryQFT.Preprocessing.Schedule.correct,
            `UnitaryQFT.Preprocessing.Schedule.deliver_correct,
            `UnitaryQFT.Preprocessing.Schedule.repeated_calls,
            `UnitaryQFT.Preprocessing.Wired.Digits.signed,
            `UnitaryQFT.Preprocessing.Wired.Digits.answer_ok,
            `UnitaryQFT.Preprocessing.Wired.Digits.linear,
            `UnitaryQFT.Preprocessing.Wired.Digits.verified,
            `UnitaryQFT.Preprocessing.Wired.Reciprocal.power_sum,
            `UnitaryQFT.Preprocessing.Wired.Reciprocal.digit_bound,
            `UnitaryQFT.Preprocessing.Wired.Reciprocal.batch_bound,
            `UnitaryQFT.Preprocessing.Wired.Reciprocal.truncation,
            `UnitaryQFT.Preprocessing.Wired.Reciprocal.calibrated,
            `UnitaryQFT.Preprocessing.Wired.Select.multiselect,
            `UnitaryQFT.Preprocessing.Wired.Select.linear,
            `UnitaryQFT.Preprocessing.Wired.Select.marked_ok,
            `UnitaryQFT.Preprocessing.Wired.Select.hybrid_ok,
            `UnitaryQFT.Preprocessing.Wired.Select.hybridCode,
            `UnitaryQFT.Preprocessing.Wired.Select.Ready.charge,
            `UnitaryQFT.Preprocessing.Wired.Select.sized,
            `UnitaryQFT.Preprocessing.Wired.Select.sampler,
            `UnitaryQFT.Preprocessing.Wired.Order.sort_bound,
            `UnitaryQFT.Preprocessing.Wired.Order.query_ok,
            `UnitaryQFT.Preprocessing.Wired.Order.queryCode,
            `UnitaryQFT.Preprocessing.Wired.Order.markAll,
            `UnitaryQFT.Preprocessing.Wired.Select.retrieve,
            `UnitaryQFT.Preprocessing.Wired.Select.requested,
            `UnitaryQFT.Preprocessing.Wired.Outer.parameters,
            `UnitaryQFT.Preprocessing.Wired.Outer.Parameters.generated,
            `UnitaryQFT.Preprocessing.Wired.Compact.routed,
            `UnitaryQFT.Preprocessing.Wired.Compact.machine,
            `UnitaryQFT.Preprocessing.Wired.Compact.Machine.works,
            `UnitaryQFT.Preprocessing.Wired.Compact.Machine.bound,
            `UnitaryQFT.Preprocessing.Wired.Compact.Machine.forward,
            `UnitaryQFT.Preprocessing.Wired.Compact.Machine.reverse,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.witness,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.trials,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.candidate_size,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.precise,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.criteria,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.probe_out,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.single,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.chosen_fits,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.scan_bound,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.Settings.at_side,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.prepared,
            `UnitaryQFT.Preprocessing.Wired.SeedMaker.seed_tables,
            `UnitaryQFT.Preprocessing.Wired.Small.guess_exists,
            `UnitaryQFT.Preprocessing.Wired.Small.runSlice_cost,
            `UnitaryQFT.Preprocessing.Wired.Small.joint,
            `UnitaryQFT.Preprocessing.Wired.Small.sampler_exists,
            `UnitaryQFT.Preprocessing.Wired.Small.sampler_size,
            `UnitaryQFT.Preprocessing.Wired.Inner.setup_exists,
            `UnitaryQFT.Preprocessing.Wired.Inner.Setup.short_has,
            `UnitaryQFT.Preprocessing.Wired.Inner.omitted_expand,
            `UnitaryQFT.Preprocessing.Wired.Series.Parts.accuracy,
            `UnitaryQFT.Preprocessing.Wired.Series.build_has,
            `UnitaryQFT.Preprocessing.Wired.Inner.combined_size,
            `UnitaryQFT.Preprocessing.Wired.Inner.candidate_guarantee,
            `UnitaryQFT.Preprocessing.Wired.Inner.smaller_seed,
            `UnitaryQFT.Preprocessing.Wired.Payloads.evaluate,
            `UnitaryQFT.Preprocessing.Wired.Payloads.average,
            `UnitaryQFT.Preprocessing.Wired.Payloads.bundle_has,
            `UnitaryQFT.Preprocessing.Wired.Payloads.pipeline_has,
            `UnitaryQFT.Preprocessing.Wired.Payloads.linear,
            `UnitaryQFT.Preprocessing.Wired.Payloads.certified,
            `UnitaryQFT.Preprocessing.Wired.Pivots.Route.conditional_mean,
            `UnitaryQFT.Preprocessing.Wired.Pivots.sampler,
            `UnitaryQFT.Preprocessing.Wired.Pivots.mean_adjust,
            `UnitaryQFT.Preprocessing.Wired.Pivots.setRows,
            `UnitaryQFT.Preprocessing.Wired.Pivots.choose,
            `UnitaryQFT.Preprocessing.Wired.Pivots.sample_le,
            `UnitaryQFT.Preprocessing.Wired.Pivots.op_bound,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.sampler_mean,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.Code.sampleKey,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.Code.accept_iff,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.Code.above,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.Code.few,
            `UnitaryQFT.Preprocessing.Wired.BitPlans.Code.gather,
            `UnitaryQFT.Preprocessing.Wired.Arguments.fixed,
            `UnitaryQFT.Preprocessing.Wired.Arguments.inputs_valid,
            `UnitaryQFT.Preprocessing.Wired.Arguments.phase_ideal,
            `UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.product_size,
            `UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.accuracy,
            `UnitaryQFT.Preprocessing.Wired.Arguments.Matrices.calibrated,
            `UnitaryQFT.Preprocessing.Wired.Encoder.uniform,
            `UnitaryQFT.Preprocessing.Wired.Encoder.tower_prints,
            `UnitaryQFT.Preprocessing.Wired.Encoder.neighbor_eq,
            `UnitaryQFT.Preprocessing.Wired.Encoder.prepare_bound,
            `UnitaryQFT.Preprocessing.Wired.Plan.Computes.pair,
            `UnitaryQFT.Preprocessing.Wired.Plan.Computes.chain,
            `UnitaryQFT.Preprocessing.Wired.Plan.Computes.act,
            `UnitaryQFT.Preprocessing.Wired.Plan.Computes.use,
            `UnitaryQFT.Preprocessing.Wired.scatter_has,
            `UnitaryQFT.Preprocessing.Wired.distribute_has,
            `UnitaryQFT.Preprocessing.Wired.Net.Prints.link,
            `UnitaryQFT.Preprocessing.Wired.Net.Prints.split,
            `UnitaryQFT.Preprocessing.Wired.Net.Incidence.prints,
            `UnitaryQFT.Preprocessing.Wired.Net.inject_prints,
            `UnitaryQFT.Preprocessing.Wired.pool_diagonal,
            `UnitaryQFT.Preprocessing.Wired.pool_move,
            `UnitaryQFT.Preprocessing.Wired.layers_match,
            `UnitaryQFT.Preprocessing.Wired.layer_budget,
            `UnitaryQFT.Preprocessing.Wired.add_has,
            `UnitaryQFT.Preprocessing.Wired.add_size,
            `UnitaryQFT.Preprocessing.Wired.mean_has,
            `UnitaryQFT.Preprocessing.Wired.boost_has,
            `UnitaryQFT.Preprocessing.Wired.mark_has,
            `UnitaryQFT.Preprocessing.Wired.local_has,
            `UnitaryQFT.Preprocessing.Wired.match_table,
            `UnitaryQFT.Preprocessing.Wired.Has.seq,
            `UnitaryQFT.Preprocessing.Wired.Has.hide,
            `UnitaryQFT.Preprocessing.Wired.literal_has,
            `UnitaryQFT.Preprocessing.Wired.Has.adj,
            `UnitaryQFT.Preprocessing.Wired.Has.amplifyList,
            `UnitaryQFT.Preprocessing.Wired.Has.conditional,
            `UnitaryQFT.Preprocessing.Bootstrap.total,
            `UnitaryQFT.Preprocessing.Bootstrap.criteria,
            `UnitaryQFT.Preprocessing.Bootstrap.probe_out,
            `UnitaryQFT.Preprocessing.Bootstrap.search_le,
            `UnitaryQFT.Preprocessing.Bootstrap.fourier,
            `UnitaryQFT.Preprocessing.Bootstrap.from_product,
            `UnitaryQFT.Preprocessing.Graph.Program.graph_eq,
            `UnitaryQFT.Preprocessing.Graph.Program.select_eq,
            `UnitaryQFT.Preprocessing.Graph.Program.rectangle_sizes,
            `UnitaryQFT.Preprocessing.Graph.Program.work_le,
            `UnitaryQFT.Preprocessing.Graph.Program.read_eq,
            `UnitaryQFT.Preprocessing.Graph.Program.compiled,
            `UnitaryQFT.Preprocessing.Amplifier.cut,
            `UnitaryQFT.Preprocessing.Amplifier.step_bound,
            `UnitaryQFT.Preprocessing.Amplifier.compareMatrix,
            `UnitaryQFT.Preprocessing.Amplifier.triple_spec,
            `UnitaryQFT.Preprocessing.Amplifier.scaled_block,
            `UnitaryQFT.Preprocessing.Amplifier.finish_spec,
            `UnitaryQFT.Preprocessing.Amplifier.work_bound,
            `UnitaryQFT.Preprocessing.Amplifier.Prepared.generate_correct,
            `UnitaryQFT.Preprocessing.Amplifier.sufficiently_large,
            `UnitaryQFT.Preprocessing.Binary.readStream_eq,
            `UnitaryQFT.Preprocessing.Listing.emit_correct,
            `UnitaryQFT.Preprocessing.Listing.Control.withControl_spec,
            `UnitaryQFT.Preprocessing.Listing.guarantees,
            `UnitaryQFT.Preprocessing.Listing.work_bound,
            `UnitaryQFT.Preprocessing.Listing.reduce,
            `UnitaryQFT.Preprocessing.Listing.assembled,
            `UnitaryQFT.Preprocessing.Fast.arithmetic,
            `UnitaryQFT.Preprocessing.Fast.run_correct,
            `UnitaryQFT.Preprocessing.Fast.multiply_budget,
            `UnitaryQFT.Preprocessing.Fast.sqrt_correct,
            `UnitaryQFT.Preprocessing.Fast.Newton.corrected_eq,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.from_lists,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.available,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.inverse_error,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.budget,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.normalized,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.table_correct,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.long_error,
            `UnitaryQFT.Preprocessing.Calibration.Recenter.long_cost,
            `UnitaryQFT.Preprocessing.Calibration.joint,
            `UnitaryQFT.Preprocessing.Calibration.table_generation,
            `UnitaryQFT.Preprocessing.Calibration.Local.Valid.product,
            `UnitaryQFT.Preprocessing.Calibration.Fourier.complete,
            `UnitaryQFT.Preprocessing.Calibration.Fourier.plan_budget,
            `UnitaryQFT.Preprocessing.Calibration.Fourier.plan_eq,
            `UnitaryQFT.Preprocessing.Calibration.Fourier.cube_width,
            `UnitaryQFT.Preprocessing.Calibration.Small.operands,
            `UnitaryQFT.Preprocessing.Calibration.Small.pass_width,
            `UnitaryQFT.Preprocessing.Calibration.Root.accuracy,
            `UnitaryQFT.Preprocessing.Calibration.selected_local,
            `UnitaryQFT.Preprocessing.Calibration.Ready.bits,
            `UnitaryQFT.Preprocessing.Translate.send_eq,
            `UnitaryQFT.Preprocessing.Translate.send_cost,
            `UnitaryQFT.Preprocessing.Translate.Window.cost,
            `UnitaryQFT.Preprocessing.Translate.Overlap.bound,
            `UnitaryQFT.Product.Cyclic.Fixed.linear_trials,
            `UnitaryQFT.Product.Cyclic.Fixed.product_of_local,
            `UnitaryQFT.Product.Cyclic.Fixed.bounds_of_local] do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Missing theorem: {n}"
  IO.println s!"Kernel replay passed for {total} distinct declarations in {modules} modules."
  IO.println s!"Other entries: {repeated} identical theorems and {generated} compiler helpers."
