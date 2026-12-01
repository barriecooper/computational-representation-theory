module

import Incidence
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let entries := env.constants.toList
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut analyticModules : List Name := []
  for (name, _) in entries do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index]!
    if (`Incidence).isPrefixOf moduleName then
      if [`Incidence.PrincipalEML, `Incidence.PrincipalEMLExamples,
          `Incidence.PrincipalEMLFragments, `Incidence.PrincipalEMLArithmetic].contains moduleName &&
          !analyticModules.contains moduleName then
        analyticModules := moduleName :: analyticModules
      count := count + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  if count == 0 then
    throwError "No Incidence declarations found"
  unless analyticModules.length == 4 do
    throwError "Missing principal EML modules in audit coverage"
  logInfo m!"Checked transitive axiom dependencies for {count} Incidence declarations"
