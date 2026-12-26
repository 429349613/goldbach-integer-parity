import Lean
import IntegerParity

/-!
# Axiom audit for the entire IntegerParity import graph

Run after building IntegerParity. Select declarations by their defining module,
since the mathematical namespaces differ from the module names. Include private
proofs in the dependency check. Print each distinct public theorem once,
including generated projections and equations. Several modules can request
the same equation lemma. Adding an import requires no second name list.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut moduleCount : Nat := 0
  let mut checked : Std.HashSet Name := {}
  let mut printedCount : Nat := 0
  for mod in env.header.moduleNames do
    unless (`IntegerParity).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "No module data for {mod}"
    if mod != `IntegerParity then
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
    throwError "The IntegerParity import graph is empty"
  logInfo m!"IntegerParity: {moduleCount} modules, {checked.size} distinct theorems checked, {printedCount} public declarations printed (including generated declarations)"
