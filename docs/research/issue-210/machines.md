# Boolean circuits, bounded SAT and machines

This checkpoint starts at de49d1c4845026fde26b90d086f9058e94d6d6c5, the merge of PR #217. The Lake package is `crt`. The import paths are topical and the mathematical declaration namespaces remain the same. The cumulative map covers 250 live Lean sources. Every module immediately below `CRT` serves as a thematic entry point with child modules. The full `CRT` import and the standalone audit and benchmark targets remain at the package root. [Researcher approval](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7544937080) · [Live module map](live-module-map.csv) · [Moves](machines-migration.csv) · [Split ownership](machines-split-declarations.csv)

| Question | Entry point |
| --- | --- |
| Evaluate ranked Boolean circuits or reindex a graph | `CRT.Boolean.Circuits.Core` for ordered operands, equations, reindexing, schedules and charged gate counts. |
| Encode a circuit or relate it to a representation | `CRT.Boolean.Circuits.Tseitin` for CNF and bounds, `Representation` for incidence and section witnesses, and `OperandDAG` for the typed DAG adapter. `CRT.Examples.Boolean.Circuits` holds the sharing, constant and contradiction circuits. |
| Solve a supplied bounded-interface decomposition | `CRT.SAT.Bounded.Core` for checked decomposition and solver. Use `Cost`, `Trace`, `Observers` or `ObserverLaws` for the named refinements. |
| Compare boundary summaries or count recovery information | `CRT.SAT.Bounded.Summaries` for finite relations, equality cuts and rectangle bounds. Use `CRT.SAT.Affine.Rows.Semantics` for linear and affine semantics, `Rows.Cost` for row algorithm charges, `Summaries` leaves for graph summaries, and `Results.MatrixRecovery` for the matrix family and code bound. |
| Relate a bounded table to Mathlib TM0 | `CRT.Machines.TM0.Core` for finite table and one-step semantics, `Trace` for legal runs and observer projection, `Cost` for the measured tariffs. The walk and looping fixtures are in `CRT.Controls.Machines.TM0`. |
| Construct the bounded Post SAT instance or check its costs | `CRT.Machines.NativePost.Net`, `Layer`, `Run`, `CNF`, `Encoding`, `Reduction` and `ConstructionCost` are the theory path. The executable checks live in `CRT.Controls.Machines.NativePost`. |

Source and compiled references identify the dependencies behind the splits. The Boolean core keeps `Node.map` and its simp lemmas for the Native Post net and join. The fixed-input CNF and the incidence translation enter the Post development where they are used. The bounded SAT controls import the actual sharing and contradiction fixtures, including their executable providers. The trace proof uses only `SATSummary.eval_literals`, so `ClauseSemantics` supplies that existing lemma to both the trace and summary modules. The SAT benchmark explicitly imports summaries for its equality case. [Compiled baseline references](machines-baseline-uses.csv)

The affine row charge code uses the general row and composition operations. Its import continues to expose `Row.linear` and row and summary semantics. The general semantics use `Row.eval_zero` from the witness module and `Accepts` from projection. Matrix recovery consumes `summary_affine` and stays with the calibration lower bound. The narrower TM0 step module depends on Mathlib's TM0 model. The trace imports observer erasure, and the cost leaf adds the observer tariff. Native Post layers use the step model and the bounded run uses the trace. Generic observer algorithms stay in `CRT.Execution.Observers`.

Native Post request and construction controls import fixtures explicitly. Checked construction theory never imports them. The execution, request, join and construction commands still run during a full build. The four malformed bitstream guards now run from the encoding control leaf. All original fuel, input widths and comparisons are preserved. The baseline construction controls already lived outside the theory path. This checkpoint separates the fixture dependency from the execution and request command modules and keeps qualified theory imports available.

These modules certify the supplied finite table, bounded fuel, explicit width and storage models, and the stated source-level tariffs. Sequential bit-machine simulation, symbolic serialization and fuel scheduling remain research questions under the existing programme. [Programme](../programme.md) · [Execution scope](../../../lean/statements/execution.md)

## Import closure

The counts follow compiled ordinary and meta import edges and exclude the selected module itself.

| Entry point | Baseline project / total | Successor project / total |
| --- | ---: | ---: |
| Ranked circuit core | 8 / 2,678 for the mixed predecessor | 0 / 2,392 |
| Circuit Tseitin encoding | 8 / 2,678 for the mixed predecessor | 1 / 2,396 |
| Affine row charges | 24 / 3,010 | 16 / 2,995 |
| Bounded SAT trace | 12 / 2,664 | 12 / 2,661 |
| Bounded TM0 table and steps | 5 / 2,382 for the mixed predecessor | 0 / 2,377 |
| Bounded TM0 trace | 5 / 2,382 for the mixed predecessor | 5 / 2,382 |
| Native Post net | 9 / 2,679 | 1 / 2,393 |
| Native Post construction theory | 29 / 2,707 | 22 / 2,569 |
| Native Post execution fixtures | 22 / 2,700 for execution controls | 10 / 2,537 |
| Native Post request fixtures | 29 / 2,707 for request controls | 16 / 2,563 |
| Native Post construction controls | 33 / 2,711 | 25 / 2,572 |
| Full CRT | 235 / 4,936 | 246 / 4,947 |

The circuit and machine core omit downstream fixtures and representations from their closures. The SAT trace no longer exposes the summary lower bounds. The successor's control and fixture paths remain reachable from the full root.

## Actual-source Lean server trials

Each sample started `lake env lean --server` over the built checkout, opened the source, waited for diagnostics, and requested `$/lean/plainGoal`. An in-memory edit wrapped a tactic in one branch of `first` in the proofs of `Circuit.execute_correct`, `next_none_iff` and `eliminationCharges_bound`. The goal request used the preceding tactic as the stable anchor. All 18 trials returned equal goals before and after the edit and zero warnings or errors.

| Probe | Checkout | Open to goal, s | Edit to goal, s | Sampled process-tree RSS, MiB |
| --- | --- | ---: | ---: | ---: |
| Boolean schedule | before | 6.09 (5.33–14.32) | 3.23 (2.03–3.59) | 1546 (1541–1756) |
| Boolean schedule | after | 2.54 (2.53–2.74) | 0.07 (0.07–0.24) | 1213 (1212–1231) |
| TM0 step | before | 2.57 (2.43–6.29) | 0.30 (0.13–1.45) | 1210 (1196–1528) |
| TM0 step | after | 2.52 (2.47–2.60) | 0.17 (0.13–0.23) | 1214 (1190–1230) |
| Affine elimination charge | before | 3.60 (3.45–31.85) | 0.24 (0.23–0.27) | 1402 (1400–1737) |
| Affine elimination charge | after | 3.34 (3.08–3.46) | 0.23 (0.23–0.27) | 1406 (1396–1408) |

These are medians and ranges over three processes per source and checkout. OS cache residency was uncontrolled. The split changes source size for the circuit and TM0 probes. RSS is a sample after the edit. The TM0 and affine observations show overlapping timing ranges. [Raw trials](machines-source-trials.csv)

## Verification

The retained pinned toolchain and project dependency cache were available at the accepted baseline. Build invocations consumed 117.900s in total, including the exploratory attempts, a successful incremental build after the final import changes in 12.469s, and the final no-change replay in 1.862s. Initial narrow imports exposed specific order, integer cast and simp providers, and the executable fixture extractions required explicit meta imports. The final strict audit, SAT benchmark source and erasure benchmark source passed in 4.312s, 2.626s and 1.137s. Audit checked 11,303 declarations, including 1,966 private declarations, across 247 library modules.

Source comparison checked 232 other sources and 189 split declaration blocks, as well as the relocated control commands. The compiled comparison took 20.134s and checked 9,334 public names, 1,960 retained private names, 3,870 definition bodies and 903 direct import records with flags. It checked 34 types and eight bodies by kernel definitional equality, including the generated map matcher and definitionally equal `Nat` instance paths. Six numbered private proof artifacts inside `NativePost.update_correct` and `NativePost.Net.join` have regenerated types. The source proofs still match and the new artifacts are covered by Audit. Six lazy clause-matcher artifacts retired and nine matcher or proof artifacts appeared. The [exact metadata map](machines-generated-mapping.csv) and comparison source record the individual exceptions.

The strict standalone checks covered the bounded SAT and affine row controls, the TM0 controls, and Native Post execution, request, encoding and join controls. The native erasure benchmark built in 0.804s and ran in 0.075s. Its 36 occurrence-control rows matched the accepted reference after excluding elapsed time. [Occurrence reference](../../mathematics/execution/event-erasure-occurrence-control.csv)

Running the construction control source with `lake env lean -DwarningAsError=true -Dprofiler=true` took 4.497s before and 3.962s after. The profiler attributed 2.67s and 2.56s to interpretation. The corresponding standalone compiled imports took 1.734s and 1.852s and emitted no control output. The 12 command outputs, including the fuel-seven, fuel-six, width-32 and rejected-input cases, agreed in every recorded field after excluding microseconds. These paired observations distinguish source execution from ordinary olean loading.

## Reproduction

Run the [pinned build, audit and benchmark commands](../../../lean/README.md#reproduce-the-verification) from `lean/`. With a compiled olean directory for the accepted baseline, run

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-machines.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/machines-migration.csv \
  ../docs/research/issue-210/machines-split-declarations.csv \
  ../docs/research/issue-210/machines-generated-mapping.csv
```

The direct generic holomorphic-section source probe, actual VS Code InfoView, authenticated GitHub rendering and the publication successor evidence belong to final integration.
