import Incidence
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  -- An ordinary import environment includes private data from the module graph.
  let env := (← getEnv).setExporting false
  let source ← IO.FS.realPath (← getFileName)
  let some root := source.parent | throwError "Cannot locate the Lean source directory"
  let files ← (root / "Incidence").walkDir
  let required := #[`Incidence] ++ (files.filterMap fun file =>
    if file.extension == some "lean" then
      let parts := (file.withExtension "").components.drop root.components.length
      some (parts.foldl Name.str Name.anonymous)
    else none)
  if required.size ≤ 1 then
    throwError "No Incidence module sources found"
  let imported := env.header.moduleNames.filter fun name => (`Incidence).isPrefixOf name
  let missing := required.filter fun name => !imported.contains name
  unless missing.isEmpty do
    throwError "Missing Incidence modules in audit coverage: {missing}"
  let extra := imported.filter fun name => !required.contains name
  unless extra.isEmpty do
    throwError "Imported Incidence modules without current source: {extra}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut privateCount : Nat := 0
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index]!
    if (`Incidence).isPrefixOf moduleName then
      count := count + 1
      if isPrivateName name then
        privateCount := privateCount + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  if privateCount == 0 then
    throwError "No private Incidence declarations found in audit"
  logInfo m!"Checked transitive axiom dependencies for {count} Incidence declarations ({privateCount} private) across {required.size} modules"
