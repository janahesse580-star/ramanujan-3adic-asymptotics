import Lean
import Lean.Replay

/-!
Read the project's object files as data. Import only the external dependencies
into a second environment, then submit the project declarations to Lean's
kernel again. No project module is imported into the replay environment.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut work : Array Name := #[`Ramanujan]
  let mut seen : NameSet := {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut thms := 0
  while work.size > 0 do
    let mod := work.back!
    work := work.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    if !((`Ramanujan).isPrefixOf mod) then
      base := base.push { module := mod }
      continue
    let (data, _) ← readModuleData (← findOLean mod)
    for imp in data.imports do work := work.push imp.module
    IO.println s!"Module {mod}: {data.constants.size} local constants"
    count := count + 1
    for ci in data.constants do
      if ci.isAxiom then throw (IO.userError s!"Unexpected axiom {ci.name}")
      if let .thmInfo _ := ci then
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe theorem {ci.name}")
        thms := thms + 1
      decls := decls.insert ci.name ci
  let initial ← importModules base {} (trustLevel := 0)
  for name in initial.header.moduleNames do
    if (`Ramanujan).isPrefixOf name then throw (IO.userError "Project leaked into initial environment")
  let checked ← Environment.replay decls initial
  let mut safe := 0
  for (name,ci) in decls.toList do
    if !ci.isUnsafe && !ci.isPartial then
      unless checked.contains name do throw (IO.userError s!"Not replayed: {name}")
      safe := safe + 1
    else IO.println s!"Compiler declaration omitted by replay: {name}"
  unless checked.contains `Ramanujan.main do throw (IO.userError "Main theorem missing")
  unless checked.contains `Ramanujan.Analytic.original_result do
    throw (IO.userError "Result for the actual function missing")
  for name in [`Ramanujan.Analytic.positive_orders, `Ramanujan.Analytic.explicit_statement,
      `Ramanujan.Analytic.eta_and_theta, `Ramanujan.Analytic.watson] do
    unless checked.contains name do throw (IO.userError s!"Missing theorem: {name}")
  IO.println s!"PASS: {count} project modules, {thms} theorem declarations, {safe}/{decls.size} constants checked. No project axioms."
