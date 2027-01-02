import Lean
import IntegerParity
import NapIntegerParity

/-!
# Unified axiom audit for IntegerParity and NapIntegerParity

Run after building `IntegerParity` and `NapIntegerParity`. Select declarations
by their defining module, since the mathematical namespaces differ from the
module names. Include private proofs in the dependency check. Print each
distinct public theorem once, including generated projections and equations.
Adding an import requires no second name list.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut mainModules : Nat := 0
  let mut napModules : Nat := 0
  let mut checked : Std.HashSet Name := {}
  let mut printedCount : Nat := 0
  for mod in env.header.moduleNames do
    let isMain := (`IntegerParity).isPrefixOf mod
    let isNap := (`NapIntegerParity).isPrefixOf mod
    unless isMain || isNap do continue
    let some idx := env.getModuleIdx? mod | throwError "No module data for {mod}"
    if isMain && mod != `IntegerParity then
      mainModules := mainModules + 1
    if isNap && mod != `NapIntegerParity then
      napModules := napModules + 1
    for ci in env.header.moduleData[idx]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then
        throwError "Unexpected axiom {n} in {mod}"
      if let .thmInfo _ := ci then
        if checked.contains n then continue
        checked := checked.insert n
        for dep in (← collectAxioms n) do
          unless [`propext, `Classical.choice, `Quot.sound].contains dep do
            throwError "{mod}: theorem {n} depends on unexpected axiom {dep}"
        unless isPrivateName n || n.isInternal do
          let cmd ← `(command| #print axioms $(mkIdent n))
          elabCommand cmd
          printedCount := printedCount + 1
  if mainModules == 0 || napModules == 0 || printedCount == 0 then
    throwError "The unified IntegerParity + NapIntegerParity import graph is empty"
  logInfo m!"Unified audit: IntegerParity ({mainModules} modules) + NapIntegerParity ({napModules} modules), {checked.size} distinct theorems checked, {printedCount} public declarations printed (including generated declarations)"
