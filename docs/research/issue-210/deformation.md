# Algebraic deformation and witness theory checkpoint

This report records a pre-CRT checkpoint. Use the [CRT migration](crt-root.md) for current import paths.

This batch starts from accepted main `53f0a8f9336d07e04321bc4d2cf847e34127d2fc`, the merge of the [execution checkpoint](execution.md). The [declaration migration map](deformation-migration.csv) records the new owner of each handwritten declaration from the three mixed modules, including private helpers. Declaration names still use their existing namespaces. [Researcher approval](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7531772782)

## Reading paths

| Role | Entry point |
| --- | --- |
| Reusable theory | Import [Algebraic.Deformation](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation.lean) for generic coefficient deformation, transport and replay. The smaller [SlotForms](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/SlotForms.lean) leaf provides input and register slots, variations and the first-register differential. [ReadoutDirections](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/ReadoutDirections.lean) adds the generic readout-only rule. |
| Specific research results | [ZeroProduct](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/Results/ZeroProduct.lean) records the zero-product image and obstruction comparison. [SquareReplay](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/Results/SquareReplay.lean) records the frozen and varying square-prefix comparison. [SquareTransfer](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/Results/SquareTransfer.lean) records the scaled-square arrow and transfer response. [BinaryQuiverComparisons](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/Results/BinaryQuiverComparisons.lean) contains the exact numerical and rank comparisons. |
| Worked constructions used by proofs | [SquarePrograms](https://github.com/barriecooper/computational-representation-theory/blob/37431eb033195390d06b350ab000055af3cf0b38/lean/Incidence/Algebraic/Deformation/Results/SquarePrograms.lean) provides the common one- and two-register witnesses and the first-register value. These definitions occur in theorem statements and are reused by the square fold, specialization and joint replay. |
| Regression controls and benchmarks | The full `Incidence` root still contains every checked comparison and separate executable control. Both benchmark sources and the execution-specific example imports retain their existing scope. |

The [baseline reference inventory](deformation-baseline-uses.csv) records direct compiled constant references in declaration types and available bodies, including proofs, from other project modules to the three mixed modules. It captures positive dependencies. Tactic syntax, notation, instance discovery and unused public re-exports also need checking. The compile pass revealed that square directions had inherited `evaluateForm_slots` through the old quiver controls. It now imports the actual provider, `ProductWitnessAffineTransport`. Joint square likewise imports `ProductWitnessDegree` for `J_degree_le`.

The important retained dependencies are explicit. The parameter and rank modules name `zeroZero` and `xZero` in their results. The joint-square lemmas use `squareTarget`, `suppliedSquare` and the proved replay-identity comparison. Square fold and quiver specialization genuinely use `scaledSquare_arrow`, and specialization also uses `scaledSquare_readout`. Ramification cites only `J_readout_only` from the old replay comparison module. Its powered-chart consumer chain continues to use the original ramification statements. The binary numerical comparisons have no demonstrated downstream theory consumer in this batch, and remain available through the explicit result module and the full root.

The old mixed module paths have no forwarding shims. The migration CSV identifies the correct smaller imports for existing clients. The atlas pilot's historical polynomial-lift roots are outside this batch. For a current export, use the migration map for defining-module selectors and source links. Historical source and provenance references continue to refer to their original revision. [Atlas baseline](README.md#what-the-inventory-covers) · [Source provenance](../../contributing/source-provenance.md)

## Reproduction

Run from `lean/` with the committed pins.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true SATBenchmark.lean
lake env lean -DwarningAsError=true EventErasureBenchmark.lean
```

On the retained Lean 4.36.0 build tree, the final build passed in 11.723s. The standalone strict audit and benchmark source checks passed in 3.721s, 2.371s and 1.046s respectively. The recursive audit covered 216 modules and 11,299 declarations, including 1,966 private declarations. The two earlier build attempts exposed implicit import dependencies and one stale namespace opening. The successor names the needed providers directly.

The same-pin downstream project used the [path dependency recipe](../../../lean/README.md#use-a-module-from-another-lean-project). Its narrow `module` publicly imports `Incidence.Algebraic.Deformation`, calls `J_readout_only` with named arguments and checks the imported `eval_inputForm` simp rule. The narrow module checks that the zero-product and square witnesses are absent. The strict narrow and full checks took 4.333s and 4.700s. The full import checks their public visibility, including the zero-product obstruction, frozen-square comparison, exact numerical response rank and scaled-square upstream response.

Build the accepted baseline separately and pass its Lake olean directory to the [comparison template](compare-deformation.lean.in).

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-deformation.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/deformation-migration.csv
```

### Declaration identity

All 59 moved handwritten declaration blocks, including their annotations, match the baseline text. The compiler comparison matched 9,332 existing public names and 1,966 private declarations. It verified their kinds, universe arities, root visibility and types. It checked the outer binder labels and binder annotations of all 54 moved public source declarations and compared 3,870 definition bodies. Seven private names receive their new module prefix. The declaration map also records three equation theorems whose generated ownership changes at the consuming module.

Nine types and seven bodies required canonical binder or universe metadata comparisons. Separately, the compiler now produces the auxiliary `inputReadoutDirection._proof_1`. The readout definition body and its generated equation type use Lean kernel definitional equality to account for the changed elaborated proof term. No source-level definition, theorem statement or attribute changed. The narrow downstream check exercises the moved simp rule and named readout arguments. The strict audit checks the axioms of the generated proof along with every other declaration.

### Import closure

Module headers provide the complete direct import edges, including public and meta flags. Counts follow those edges recursively and exclude the named root. The comparison template reports direct project edges for the focal modules and lists the concrete result modules remaining in each closure.

| Import | Baseline project / total | Successor project / total | Concrete dependencies removed or retained |
| --- | ---: | ---: | --- |
| Affine transport | 14 / 4,673 | 13 / 4,656 | Drops zero-product results. |
| Replay | 15 / 4,674 | 15 / 4,658 | Drops zero-product results. |
| Quiver | 15 / 4,674 | 14 / 4,657 | Drops zero-product results. |
| Ramification | 33 / 4,698 | 26 / 4,681 | Drops all three mixed controls. |
| Powered-chart obstruction gluing | 36 / 4,701 | 29 / 4,684 | Drops the same controls through ramification. |
| Parameter and ranks, each | 14 / 4,673 | 15 / 4,674 | Retains the zero-product witness results. |
| Square fold | 23 / 4,682 | 18 / 4,661 | Retains square programs and transfer, drops binary comparisons and zero-product results. |
| Joint square | 30 / 4,694 | 29 / 4,683 | Retains square programs, replay and transfer. |
| Generic deformation aggregate | New | 17 / 4,660 | Reaches no moved concrete result. |
| Full Incidence | 210 / 4,911 | 215 / 4,916 | Retains all the checked results. |

[Rendering guidance](../../contributing/README.md#markdown-mathematics) still applies. Authenticated rendering and VS Code InfoView remain separate checks.

### Existing-source goal probes

Each trial ran a fresh `lake env lean --server` over prebuilt dependencies, using the same pinned toolchain on the two-effective-CPU, 8 GiB Cloud Linux host. Through LSP I opened the actual AffineTransport or Ramification file, waited for diagnostics and requested a goal at the chosen tactic. The in-memory edit wraps `rw [J_eq_dual, J_eq_dual, dualOutput_pull]` or `rw [J_readout_only]` in `first | …`. After the versioned diagnostic barrier, I requested a goal inside that branch. The source was untouched on disk. Each reported trial verified identical nonempty goals before and after with no warnings or errors.

| Actual source | Phase | Open to first verified goal (s) | Edit to verified goal (s) | Sampled process-tree RSS (MiB) |
| --- | --- | ---: | ---: | ---: |
| ProductWitnessAffineTransport | before | 13.845 (11.468–18.292) | 0.630 (0.491–1.403) | 2157 (2083–2159) |
| ProductWitnessRamification | before | 5.656 (5.136–5.889) | 0.421 (0.320–0.775) | 1929 (1905–1930) |
| ProductWitnessAffineTransport | after | 8.695 (7.760–10.305) | 0.784 (0.584–0.786) | 2073 (2047–2073) |
| ProductWitnessRamification | after | 4.672 (4.599–5.084) | 0.423 (0.412–0.533) | 1901 (1897–1906) |

Cells give the median and range of three successful trials. The same source edit and protocol were applied on both revisions. The baseline trials overlapped incremental builds, and the successor trials overlapped downstream checks. Shared-host load and filesystem cache residency are uncontrolled. RSS is a sample at goal readiness and may count shared pages twice. The dependency reduction is measured. These timings alone cannot establish an InfoView speedup. [Individual source trials](deformation-source-trials.csv)
