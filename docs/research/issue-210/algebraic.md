# Algebraic topical layout

This checkpoint starts from `f24988d5bd2e0838ce123b6528b644c49adb1b80`, the accepted merge of PR #214. The [batch map](algebraic-migration.csv) records 51 path changes. The [live module and role index](live-module-map.csv) connects the original inventory to every current source, including the execution and deformation splits. One historical module can have multiple live rows. The historical inventory, declaration-specific split maps and root migration snapshot retain their original meanings. [Issue #210](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7534371970)

| Reader's goal | Start with |
| --- | --- |
| Affine boundary, incidence and parameter-family theory | `CRT.Algebraic.Affine` or the individual leaves under `CRT.Algebraic.Affine.*`. |
| Product-program representations and filtered spans | `CRT.Algebraic.Programs`. The `UnivariateProduct` and `MultivariateProduct` leaves retain separate APIs and proofs. |
| Generic witness differential, coefficient transport, replay and obstruction | `CRT.Algebraic.Deformation` for slot forms, readout directions and replay. Choose `CRT.Algebraic.Deformation.RelativeObstruction`, `InputJet` or `Quivers.Transfer` when those interfaces are needed. |
| Algebraic chart and quotient theory | `CRT.Algebraic.Geometry.ProjectiveQuotients` or `CRT.Algebraic.Geometry.GradedChartCompatibility`. For the powered-chart obstruction quotient choose `CRT.Algebraic.Geometry.Results.ChartObstructionGluing`. |
| Named witness and geometry results | `CRT.Algebraic.Deformation.Results.*` houses the existing zero-product, minimal-rank and square results. `CRT.Algebraic.Geometry.Results.*` houses the plane blow-up, Kleinian and powered-chart results. |
| Worked examples and regression controls | Import `CRT.Examples.Algebraic.Programs.FilteredSpans` for the worked filtered-span examples or the affine files under `CRT.Controls.Algebraic.Affine` for the executable comparisons. The complete `CRT` import still audits all of these. |

The quiver transfer and intertwiner files live with deformation. They express the derivative of the actual register witness and are prerequisites of the checked square results. Diamond quiver and homology modules consume those interfaces from outside the batch. Conversely the quiver transfer imports the existing presentation-contraction machinery. Giving that foundation and the Diamond results a common new home requires the later homological and foundational review.

The analytic MEL modules can consume algebraic product program interfaces without moving into the algebraic tree. The two program representations have different polynomial semantics and remain distinct. The affine Boolean row-calibration and tariff modules also remain for the later Boolean checkpoint.

Some mixed boundaries are already mathematically necessary for the imported result. `ParameterFamilies` includes general first jets and comparisons whose statements use zero-product witnesses. `WeightedChartPrograms` uses the concrete Kleinian chart construction. The shared square programs and arrow facts remain the explicit dependencies of square fold, specialization and joint-square results. These dependencies stay visible in the imports. The generic deformation aggregate still contains no result or control modules and preserves its preceding coverage.

## Verification

From `lean/`, run the pinned build, strict audit and benchmark-source commands in the [verification guide](../../../lean/README.md#reproduce-the-verification). The relocation changes source paths and import targets only. The two new aggregates are explicit additional public imports of the full root. The original module edges, import order and public/meta flags are checked by the compiler comparison. The test compares declaration ownership, names, kind, root visibility, binder labels, types and definition bodies after remapping compiler-private prefixes and accounting for generated metadata.

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-algebraic.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/algebraic-migration.csv
```

The comparison passed in 12.747s for all 9,333 public and 1,966 private declarations and 3,870 definition bodies. It mapped 498 private names and canonicalized 623 types and 250 bodies for compiler metadata and private references. The 219 baseline Lean files matched after the import substitutions and the two new full-root imports. The compiler confirmed all 1,026 original direct import records, with their flags, across 216 baseline library modules.

The pinned build reused the retained dependency cache and took 3m 9.108s. Cache acquisition and proof development were outside that measurement. The strict audit, SAT benchmark and erasure benchmark source checks passed in 5.088s, 2.874s and 1.331s. The audit checked 11,299 declarations, including 1,966 private declarations, across 218 modules. In a same-pin independent Lake project, the affine, programs, deformation and full imports passed in 1.872s, 2.454s, 2.678s and 3.237s. Those probes exercised named arguments, simp and the separation of examples and controls. Standalone checks passed for the affine controls, affine residual controls and worked filtered spans. The native erasure run matched every non-timing field of the 36 accepted occurrence records.

| Entry point | Before project / total | After project / total |
| --- | ---: | ---: |
| Affine transport | 13 / 4,656 | 13 / 4,656 |
| Ramification | 26 / 4,681 | 26 / 4,681 |
| Powered-chart obstruction gluing | 29 / 4,684 | 29 / 4,684 |
| Weighted chart programs | 16 / 4,657 | 16 / 4,657 |
| Filtered spans | 11 / 4,652 | 11 / 4,652 |
| Register quiver transfer | 14 / 4,657 | 14 / 4,657 |
| Generic deformation | 17 / 4,660 | 17 / 4,660 |
| Full CRT | 215 / 4,916 | 217 / 4,918 |
| Affine aggregate | New | 20 / 3,006 |
| Programs aggregate | New | 13 / 4,654 |

The closure counts exclude each named root. The two additional full-root modules are the new aggregates. The affine and programs aggregates reach neither examples nor regression controls. The existing graph is the same after path substitution, so this batch does not establish a speed change from reducing existing dependencies.

The [atlas](README.md#what-the-inventory-covers) can recover moved defining modules and current source paths from the cumulative map. Its historical polynomial-lift source roots remain pinned. [Rendering guidance](../../contributing/README.md#markdown-mathematics) remains in effect. Authenticated GitHub rendering and actual VS Code InfoView are separate checks.
