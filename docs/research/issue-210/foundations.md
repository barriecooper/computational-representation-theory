# Foundations, representations, transformations and homology

This [approved checkpoint](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7542723709) starts at c40849863163e221fb68def36403c5b77b7398ef, the merge of PR #216. The [module moves](foundation-migration.csv), [split ownership](foundation-split-declarations.csv) and [cumulative role index](live-module-map.csv) give the current import and source paths. Existing mathematical declaration namespaces are preserved.

| Mathematical question | Start here |
| --- | --- |
| Typed syntax, incidences and morphisms | `CRT.Foundations.Presentations` for signatures, diagrams, presentations, incidence maps and their pushout. The DAG syntax is `CRT.Foundations.DAG.Syntax`. |
| Representations and realization | `CRT.Representations.Sections` for boundary spans, section maps, realization and intrinsic cost. Descent and folding live under `CRT.Representations.Unfolding`. Weighted stored cost is a separate syntax charge in `CRT.Foundations.Presentations.Cost`. |
| Composition, gluing and extension | `CRT.Representations.Gluing.Composition` handles pullback and compatible pairs, and `CRT.Representations.Gluing.Budget` their budgets. The polynomial and holomorphic interfaces are `CRT.Representations.Sections.PolynomialGluing` and `CRT.Analytic.Sections.ReadoutGluing`. The named logarithm obstruction lives in `CRT.Analytic.Sections.Results.LogReadout`. |
| Transformations | `CRT.Transformations.PresentationContraction`, `PolynomialLift`, `BlockPolynomialLift`, `PartitionWitness` and the `Reciprocal` leaves provide distinct interfaces. |
| Reusable column constructions | `CRT.Homological.ProjectiveColumns` gives idempotent columns and their semilinear comparison. `ColumnCharacters` gives modules induced by complex characters and the simple-module criterion. `ColumnHom` gives the Hom map and its value equivalence. |
| Named calculations and examples | The Diamond family, path algebra, complexes, resolutions and quotient homology are in the `CRT.Homological.Quivers.Results.Diamond` leaves. Shared arithmetic, pushout, cost and unfolding examples use explicit imports under `CRT.Examples`. |

The checked `Hom` and `BoundarySpan.Map` interfaces specify the morphism data used here. The pushout has its stated universal property and the gluing laws use compatible lifts with the declared hypotheses. The complexes and Hom results apply to the specified modules. General categories of representations, sheaves, categorical limits or colimits beyond the checked constructions, abelian or derived structures, and cycles remain programme questions. [Research programme](../programme.md) · [Standing Issue #1](https://github.com/barriecooper/computational-representation-theory/issues/1)

Register transfer and the intertwiner remain under `CRT.Algebraic.Deformation.Quivers`. Transfer uses generic presentation contraction, and the Diamond family uses the checked coefficient specialization. These are directed cross-topic dependencies. Revising the witness or presentation model requires a separate mathematical decision.

The old composition-cost module bundled generic budgets, two general gluing interfaces and the fixed punctured-log comparison. The shared arithmetic example uses the generic `Pushout.composedClass` and `Pushout.composed_within`. It imports its vector notation and `fin_cases` providers explicitly. The column and character splits preserve existing declaration names and instances. Diamond calculations retain their actual source-resolution, supported-image and base-change prerequisites. [Compiled baseline references](foundation-baseline-uses.csv)

## Import boundaries and verification

The closure counts follow compiled import headers, including meta imports, and exclude each entry point itself.

| Entry point | Baseline project / total | Successor project / total |
| --- | ---: | ---: |
| Shared arithmetic example | 16 / 4,641 | 10 / 2,678 |
| Generic composition budget | 15 / 4,640 in the mixed predecessor | 9 / 2,675 |
| Generic projective columns | 22 / 4,670 in the mixed predecessor | 0 / 2,941 |
| Diamond projective columns | 22 / 4,670 | 23 / 4,671 |
| Generic column character and Hom | Previously in Diamond modules | 1 / 3,597 and 2 / 3,598 respectively |
| Presentation contraction | 0 / 2,905 | 0 / 2,905 |
| Presentations and sections aggregates | New | 2 / 2,401 and 8 / 2,674 respectively |
| Full CRT | 227 / 4,928 | 235 / 4,936 |

The shared arithmetic example no longer imports the analytic and polynomial gluing results. The generic homological imports do not reach Diamond results. The Diamond-specific modules retain their dependencies and add the extracted providers. The two thematic aggregates and six net split modules account for the full-root increase. Existing source identities were checked for 227 other files and 73 declaration or instance blocks across the four split files. The cumulative index covers all 239 live Lean sources.

The final incremental build took 37.120s on the retained dependency cache after an earlier import-discovery pass. The initial pass showed the worked arithmetic example needed explicit notation and tactic providers. Cache acquisition and proof development are outside these timings. The standalone strict audit, SAT benchmark and erasure benchmark source checks passed in 4.237s, 2.494s and 1.303s. Audit checked 11,300 declarations and 1,966 private declarations across 236 library modules. An independent same-pin Lake project passed presentation, section, column and full-root probes in 1.776s, 1.664s, 1.953s and 2.401s respectively, including notation, simp and separation of named results.

The compiled comparison covered 9,334 public and 1,966 private declarations, 3,871 definition bodies and 959 direct import records across 227 baseline modules. It mapped 306 generated names and normalized binder, universe or private-name metadata in 1,559 types and 596 bodies. The [generated ownership map](foundation-generated-mapping.csv) identifies named compiler-generated entries with changed owners. The comparison used structural equality after normalization.

Strict standalone checks of the worked composition example and Diamond terminal resolutions passed in 4.320s and 11.290s. Six current polynomial-lift atlas names resolved to their expected compiled owners and live source files in 6.163s. The native event-erasure executable built in 1.204s and ran in 0.160s. All 36 occurrence-control rows matched the accepted snapshot with the elapsed-time field excluded. [Accepted snapshot](../../mathematics/execution/event-erasure-occurrence-control.csv)

## Actual-source Lean server trials

Each sample launched `lake env lean --server` against the built checkout, opened a proof source, waited for diagnostics, and requested `$/lean/plainGoal`. The in-memory edit wrapped the existing composition rewrite or regular-column `exact sub_eq_zero` in a one-branch `first`. The regular-column request used the preceding `change` tactic as its stable anchor. All 12 retained samples returned equal goals before and after the edit, with zero errors or warnings. The initial regular-column cursor positions returned different goal states after introducing the wrapper, so those runs were discarded and the same stable anchor was used on both checkouts.

| Probe | Checkout | Open to goal, s | Edit to goal, s | Sampled process-tree RSS, MiB |
| --- | --- | ---: | ---: | ---: |
| Worked composition | before | 4.76 (4.61–26.46) | 1.11 (0.74–1.22) | 1916 (1895–2127) |
| Regular-column proof | before | 7.72 (6.34–8.60) | 5.58 (4.44–5.79) | 2045 (1970–2072) |
| Worked composition | after | 2.70 (2.37–2.97) | 0.88 (0.20–0.90) | 1326 (1280–1333) |
| Regular-column proof | after | 2.44 (2.34–3.38) | 0.22 (0.17–0.60) | 1334 (1309–1365) |

The table shows medians and ranges for three runs per source and checkout. These trials used built artifacts, with uncontrolled operating-system cache residency. The regular-column source changed size when extracted from the Diamond file. The sampled RSS is a snapshot after the edit. [Raw observations](foundation-source-trials.csv)

## Reproduce verification

Run the pinned [build, audit and benchmark commands](../../../lean/README.md#reproduce-the-verification) from `lean/`. Given the accepted baseline's built olean directory, run

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-foundations.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/foundation-migration.csv \
  ../docs/research/issue-210/foundation-split-declarations.csv \
  ../docs/research/issue-210/foundation-generated-mapping.csv
```

The [historical atlas](README.md#what-the-inventory-covers) retains its original producer pin. Current polynomial-lift selectors live in `CRT.Transformations` and keep their declaration roots. Use the cumulative map for current source links. [Rendering guidance](../../contributing/README.md#markdown-mathematics) still applies. The generic holomorphic-section source probe is scheduled for final integration. Actual VS Code InfoView and authenticated rendering remain separate checks.
