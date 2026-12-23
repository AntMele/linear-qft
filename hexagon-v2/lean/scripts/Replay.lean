import Lean.Replay

/-!
Recheck the project declarations with Lean's kernel in an environment
containing only the external imports. Audit.lean independently checks
the transitive axiom dependencies of every entry in every module.
-/

open Lean

private def project (n : Name) : Bool :=
  (`LinearQFT).isPrefixOf n || (`UnitaryQFT).isPrefixOf n || (`HexagonV2).isPrefixOf n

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
  let src ← importModules #[{module := `HexagonV2}] {}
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
  for n in [`HexagonV2.optimal_qft, `HexagonV2.optimal_resources,
            `HexagonV2.constructions, `HexagonV2.dyadic_resources,
            `HexagonV2.expected_T, `HexagonV2.continuous_optimal,
            `HexagonV2.Continuous.Bounds.compare_free,
            `HexagonV2.Uniform.optimal, `HexagonV2.Uniform.output,
            `HexagonV2.Printing.optimal_output, `HexagonV2.WordSeeds.word_tests,
            `HexagonV2.WordSeeds.Settings.charge_bound, `HexagonV2.Calibration.overlapFrame] do
    unless (checked.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Missing theorem: {n}"
  IO.println s!"Kernel replay passed for {total} distinct declarations in {modules} modules."
  IO.println s!"Other entries: {repeated} identical theorems and {generated} compiler helpers."
