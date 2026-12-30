import CRT
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Extract compiled module headers and direct CRT expression references.
Run in the producer's pinned environment. Only the diagnostic loads CRT wholesale.
Rows M and I describe modules and imports. D and R describe owned constants and
their cross-module references. These are observations, not proof certificates. -/

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let names := env.header.moduleNames
  for m in names, data in env.header.moduleData do
    IO.println s!"M\t{m}"
    for i in data.imports do
      IO.println s!"I\t{m}\t{i.module}\t{i.isExported}\t{i.isMeta}\t{i.importAll}"
    unless (`CRT).isPrefixOf m do continue
    for ci in data.constants do
      IO.println s!"D\t{m}\t{ci.name}\t{isPrivateName ci.name}"
      for n in ci.getUsedConstantsAsSet do
        let some idx := env.getModuleIdxFor? n | continue
        let owner := names[idx]!
        if owner != m && (`CRT).isPrefixOf owner then
          IO.println s!"R\t{m}\t{ci.name}\t{owner}\t{n}"
