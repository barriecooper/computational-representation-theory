# Execution layout checkpoint

This report records a pre-CRT checkpoint. Use the [CRT migration](crt-root.md) for current import paths.

The researcher approved this first M4 batch after merging PR #211. The accepted baseline is `dec3e564f2e6574b1b2d6a998871f37c98f0308b`. The [baseline inventory](module-inventory.csv) covers the whole repository. The [migration map](execution-migration.csv) records the nine paths changed in this batch. The mixed deformation boundary is a subsequent review checkpoint. [Researcher approval](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7527407362)

## Reading and import paths

| Role | Entry point |
| --- | --- |
| General observer, runner, scan and resource theory | [Observers](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers.lean) for the thematic import. Choose [EventObserver](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers/EventObserver.lean) alone for initial state, folds and transports or [EventExecution](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers/EventExecution.lean) for fuelled execution. |
| Domain theory and specific research interfaces | [Staging](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers/EventStaging.lean), [selective erasure](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers/EventErasure.lean) and [its cost model](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Execution/Observers/EventErasureCost.lean). Erasure and its cost model are explicit leaf imports. [Execution statements](../../../lean/statements/execution.md) |
| Worked applications and motivating examples | [Examples.Execution](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Examples/Execution.lean) for Euclid and countdown. The Euclid source includes four checked boundary controls using its private countdown and nonhalting fixtures. |
| Regression controls and benchmarks | The full [Incidence root](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence.lean) covers both example files as well as the SAT, TM0 and Native Post controls. The erasure executable uses the [worked countdown construction and its proven tariffs](https://github.com/barriecooper/computational-representation-theory/blob/75a30c87c76de3e04107c87719fe687e1f30c45f/lean/Incidence/Examples/Execution/EventErasureExamples.lean) directly. The [benchmark](../../../lean/EventErasureBenchmark.lean) retains this shared program and its runtime-only variants. The independent [SAT benchmark](../../../lean/SATBenchmark.lean) retains its existing scope. |

The move preserves the original import modes in the affected files, including the meta imports in the TM0 and Native Post controls. Each moved file and its importers were compared with the baseline after applying only the path substitution. The root adds the two public thematic entry points and keeps its existing direct imports with their new paths. The narrow generic aggregate pulls in no examples or Mathlib modules. The separate example aggregate exposes the checked examples through ordinary imports.

The checked consumers use the new imports directly. The known downstream release smoke project was migrated to the new path and rechecked separately with the same pins. Existing projects pinned to historical revisions retain the historical import paths. The [provenance record](../../contributing/source-provenance.md) links the relocated modules and preserves its historical teaching-source citations.

The existing atlas pilot is pinned to historical polynomial-lift roots outside this batch. Its immutable evidence retains its original paths. For a current execution export, use the migration CSV to translate module selectors and file links while keeping declaration names. No cross-repository atlas edit is required for the existing pilot. [Atlas baseline](README.md#what-the-inventory-covers)

## Reproduction

From the repository's `lean/` directory, run the pinned Lake build and independent strict checks.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true SATBenchmark.lean
lake env lean -DwarningAsError=true EventErasureBenchmark.lean
```

The recursive audit includes both new entry points. It covers 211 modules and checks 11,298 declarations including 1,966 private declarations. The retained dependency environment was used for the incremental local build (61.697s). The standalone strict audit took 4.745s, and the SAT and erasure benchmark source checks took 2.302s and 0.973s. The hosted run starts from the exact PR revision and fetches the pinned cache.

For an independent consumer, use the [same-pin Lake recipe](../../../lean/README.md#use-a-module-from-another-lean-project). Put each of `import Incidence.Execution.Observers`, `import Incidence.Examples.Execution` and `import Incidence` in its own file. Use the theory sample in [observer laws](../../mathematics/execution/event-observer-laws.md) and the Euclid assertions in the [Lean quick start](../../../lean/README.md#run-a-small-example). For the example aggregate, the additional check is

```lean
open Incidence.Instrumentation.EventErasure.Examples

#guard (exampleProgram 5).compile occurrences count 4 4 7 == (0, 11)
```

Use `lake env lean -DwarningAsError=true <file>` on each probe. In the narrow probe, check that the runner correction, scan simulation, additive resource and staging projection theorems are available. The Euclid declaration is absent until an example import is added. In the full probe the representative theory and example declarations are available together. The downstream checks used a path dependency and the same Mathlib manifest. The narrow, example and full probes took 2.851s, 3.649s and 10.828s respectively on the retained environment. The prebuilt packages were reused with `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` to skip a redundant default cache download.

### Declaration and closure comparison

Build the baseline checkout with the same pins and run this from the successor's `lean/` directory. The first argument is the baseline Lake library directory containing `Incidence.olean`.

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-execution.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/execution-migration.csv
```

The [comparison script template](compare-execution.lean.in) checks both compiled environments. The 9,332 public names were unchanged. All 1,966 private declarations matched, with 31 private names normalized for the moved module prefix. For 175 types the comparison normalizes binder labels and universe parameter names, preserving binder annotations, universe arities and the type expression itself. It also checks each declaration kind and defining module after path mapping, and the total declaration count. The source comparison checks that hand-written declarations and executable bodies are byte-identical after import substitutions. Lean's generated binder labels and private module names can depend on the source module. The inventory comparison covers types and owners, while the strict axiom audit checks the trusted base.

| Import | Baseline project / total | Successor project / total |
| --- | ---: | ---: |
| Observer leaf | 0 / 668 | 0 / 668 |
| Runner leaf | 1 / 669 | 1 / 669 |
| Worked Euclid leaf | 2 / 670 | 2 / 670 |
| Erasure cost leaf | 4 / 672 | 4 / 672 |
| Core observer aggregate | New | 5 / 673 |
| Execution example aggregate | New | 7 / 675 |
| Full Incidence | 208 / 4,909 | 210 / 4,911 |

Counts follow the compiled import headers recursively, including meta edges, and exclude the root itself. Both full imports reach 2,685 Mathlib modules. The four existing execution leaves and both new thematic imports have zero Mathlib modules in their closures. The observer aggregate has zero example modules. The two new import-only files explain the full-root growth.

### Existing-source edit probes

This is a Lean language-server proxy on Lean 4.36.0 with prebuilt oleans. The cloud Linux host had two effective CPUs and an 8 GiB shared memory limit. The baseline used retained oleans from a checkout whose tracked Lean tree and pins are byte-identical to the accepted baseline. Each trial started `lake env lean --server` and opened the **actual source**. In `transitionCount_eq_length`, the in-memory edit wraps `rw [observation_eq_trace_fold]` in `first | …`. In `euclid_correct`, it wraps `have h := euclid_gcd_preserved (b + 1) a b` the same way. The source on disk was untouched.

Time the `initialize` response, then send `textDocument/didOpen`, wait for `textDocument/waitForDiagnostics`, and request `$/lean/plainGoal` at the edited tactic. Send `textDocument/didChange` with the replacement, wait for diagnostics at the new version and request the goal inside the `first` branch. Require an equal before/after goal with no warnings or errors. The first-goal and edit timings include the diagnostic barrier and server request. For an editor reproduction, use the same proof edits with Restart File between warm trials and time the InfoView separately.

| Source | Phase | Open to first verified goal (s) | Edit to verified goal (s) | Sampled process-tree RSS (MiB) |
| --- | --- | ---: | ---: | ---: |
| EventExecution | before | 4.013 (3.738–4.144) | 0.302 (0.292–0.342) | 855 (853–886) |
| EventExecutionExamples | before | 3.756 (2.739–3.774) | 0.282 (0.244–0.286) | 813 (775–818) |
| EventExecution | after | 3.992 (3.604–4.608) | 0.310 (0.303–0.331) | 834 (801–840) |
| EventExecutionExamples | after | 3.387 (3.188–3.980) | 0.268 (0.247–0.292) | 794 (792–796) |


Each cell gives the median and range of three successful trials. RSS is a process-tree sample near the end of the edit probe. It can count shared pages twice and does not estimate peak use. Shared host load and cache residency varied. The equivalent leaf closures stayed the same, and these trials do not establish a speedup from moving files. The new thematic entry point provides an explicit light import boundary. Local VS Code InfoView and the authenticated GitHub rendering check remain researcher-side checks. [Individual source trials](execution-source-trials.csv) · [Rendering guidance](../../contributing/README.md#markdown-mathematics)
