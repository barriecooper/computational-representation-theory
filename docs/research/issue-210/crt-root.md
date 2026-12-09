# CRT library root migration

The [researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7532454298) changes the Lean library target and module root to `CRT`. The accepted baseline is `529647b396bcec407a14c6fd8d8d665f720befc5`, the merge of PR #213. This checkpoint uses `crt` as the Lake package name. Matching the package and library names keeps the independent Lake dependency straightforward. The toolchain, Mathlib revision and dependency manifest packages are identical. The [complete migration map](crt-module-migration.csv) covers all 216 library modules, including the root and both prior topical batches.

| Use | Import |
| --- | --- |
| Full audited library | `CRT` |
| Observer theory | `CRT.Execution.Observers` |
| Worked Euclid and countdown examples | `CRT.Examples.Execution` |
| Generic deformation | `CRT.Algebraic.Deformation` |
| Concrete deformation results | The appropriate leaf under `CRT.Algebraic.Deformation.Results` |

For a current dependent project, use the [same-pin Lake recipe](../../../lean/README.md#use-a-module-from-another-lean-project) with the `crt` dependency and change the import root to `CRT`. Mathematical names such as `Incidence.Instrumentation.runObserved_correct` and `Incidence.ProductWitnessTangent.J_readout_only` still use their established namespaces. The old import paths have no forwarding modules.

## Source identity and verification

The 216 baseline library files and both benchmark sources match their successors byte for byte after import-target substitution. The audit walks `lean/CRT/` and checks definitions by their compiled **defining module**, including private and generated declarations whose names need not start with either root. The CI source-layout check uses `lean/CRT/` and the exact reviewed head. The existing benchmark executable names and logic are preserved. The local pinned build recompiled the library against the retained Mathlib cache in 5m 48.481s. The standalone strict audit and SAT and erasure benchmark checks took 4.400s, 2.374s and 0.977s respectively. The audit checked 11,299 declarations, including 1,966 private declarations, across all 216 modules.

From `lean/`, use the pinned commands in the [Lean verification guide](../../../lean/README.md#reproduce-the-verification). Given a separately built baseline, the compiler comparison is

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-crt-root.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean
```

The comparator reads the old and new compiled environments. It compares direct imports and flags for every mapped project module, declaration kinds, owners, root visibility, types, public binder labels and definition bodies. It maps compiler private names through the new module prefix and reports other compiler metadata handling. The comparison passed in 23.206s for all 9,333 public names, 1,966 private names, 3,870 definition bodies and 1,026 direct import records. All private names followed the module-prefix mapping. Structural comparison needed canonical binder or universe metadata and private-reference normalization for 4,415 types and 1,917 bodies. Public binder labels were checked separately after erasing macro scopes. The strict recursive audit independently checks every reachable project declaration's axioms.

The independent consumer resolved the package as `crt` with the existing Mathlib pin. Its narrow observer, explicit Euclid and countdown examples, narrow deformation and full imports passed in 1.579s, 3.243s, 6.982s and 3.010s. The tests checked namespace retention, named readout arguments, the slot simp rule, visible full-root results and the absence of examples from the narrow observer and deformation imports.

The native erasure executable reproduced all 36 non-timing records in its accepted occurrence-control CSV. The standalone strict Native Post construction and bounded TM0 controls passed in 5.444s and 1.649s.

## Read older evidence and update atlas exports

The [execution checkpoint](execution.md), [deformation checkpoint](deformation.md) and [original inventory](README.md) describe their accepted pre-CRT revisions. Their migration tables, timings, import snippets and declaration evidence refer to those revisions. Historical links use immutable revisions. The Frontier validation note includes a historical `import Incidence.BoundedTM0` probe with its producer revision. Remaining live `Incidence.*` references name mathematical declarations or namespaces.

Use the migration CSV for current atlas module selectors and paths. At the CRT root checkpoint, the selectors were `CRT.PolynomialLift`, `CRT.PolynomialLiftDegree`, `CRT.BlockPolynomialLift` and `CRT.BlockPolynomialLiftDegree`. Use the [cumulative module map](live-module-map.csv) for the current selectors. Keep the six `Incidence.PolynomialLift…` declaration roots as-is and build links from each defining module at the **current export revision**. The [historical atlas driver](https://github.com/barriecooper/lean-dependency-atlas/blob/main/atlas/research.sh) pins its older producer and remains a reproduction of the older export.

A compiled environment check resolved all six historical declaration roots under the new selectors. Each defining module matched a present `lean/CRT/` source file. The existing atlas repository’s historical export stays pinned to its original revision.

The checkpoint preserves the [Markdown rendering guidance](../../contributing/README.md#markdown-mathematics). Authenticated rendering and actual VS Code InfoView are separate checks.
