# What can a computation forget while preserving its answer?

[Sharing](Sharing.md) → [Cycle](Cycle.md) → [Diamond](Diamond.md)

Read the calculations and predictions in order, skipping the edits if you do not use Lean. In the local reference, links on theorem names open generated signatures beside links to their sources. Here they open the source files directly.

## Edit one calculation

Use the [pinned Linux environment](../docs/contributing/development-environment.md) from the repository root. On a fresh checkout run `scripts/lean-dev setup` first. Keep the same Elan and Mathlib cache settings.

```bash
scripts/lean-dev verify
Explorations/check.sh
```

Open **lean/** in VS Code with Lean 4 and the Elan shims on PATH. Open the printed directory with Ctrl+O even if hidden. Put the cursor on a `#eval` in the corresponding .lean file, make the chapter edit and save. Inspect the result in Lean Infoview. Recheck a saved file from the repository root, substituting your printed directory.

```bash
Explorations/check.sh --saved lean/.lake/labsXXXXXXXX/Explorations/Sharing.lean
```

Each invocation copies into a fresh ignored directory and verifies byte equality. Save valued edits outside .lake before cleanup. The templates adapt the [#267 pilot](https://github.com/barriecooper/computational-representation-theory/tree/f7d8841ab28a05a9fb65b910398980dab4c67141/Explorations) to the accepted CRT sources at f4dde3073b16bfcaf9c2200670d3ddcd02c048b1 after v0.3.0. They import CRT in one direction. Production verification excludes these templates. The separate checker compiles with warnings as errors and audits transitive axioms of compiled lab constants, including private helpers, against the same three allowed axioms as [Audit](../lean/Audit.lean). Printed evaluations are observations, not proofs.
