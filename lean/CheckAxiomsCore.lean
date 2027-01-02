import Lean
import IntegerParityCore

/-!
# Axiom audit for IntegerParityCore

Run after building `IntegerParityCore`. Enumerates every `IntegerParity.*` and
`NapIntegerParity.*` module in the `IntegerParityCore` import graph, checks all
private and public theorems against `{propext, Classical.choice, Quot.sound}`,
and rejects any custom axiom declaration.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut moduleCount : Nat := 0
  let mut checked : Std.HashSet Name := {}
  let mut printedCount : Nat := 0
  for mod in env.header.moduleNames do
    let isTarget :=
      (`IntegerParity).isPrefixOf mod ||
      (`IntegerParityCore).isPrefixOf mod ||
      (`NapIntegerParity).isPrefixOf mod
    unless isTarget do continue
    let some idx := env.getModuleIdx? mod | throwError "No module data for {mod}"
    if mod != `IntegerParityCore then
      moduleCount := moduleCount + 1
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
  if moduleCount == 0 || printedCount == 0 then
    throwError "The IntegerParityCore import graph is empty"
  logInfo m!"IntegerParityCore: {moduleCount} modules, {checked.size} distinct theorems checked, {printedCount} public declarations printed (including generated declarations)"
