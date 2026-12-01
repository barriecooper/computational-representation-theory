module

import Incidence
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let entries := env.constants.toList
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in entries do
    let some index := env.getModuleIdxFor? name | continue
    if (`Incidence).isPrefixOf env.header.moduleNames[index]! then
      count := count + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  if count == 0 then
    throwError "No Incidence declarations found"
  logInfo m!"Checked transitive axiom dependencies for {count} Incidence declarations"
