# Lean layout and interactive diagnostics proposal

This proposal uses accepted main at aa18703b1942fcaa0addc15cd14e9ba2833813b2, the merge of PR #209. The publication checkpoint stays under Issue #206. This review changes documentation and display formatting. Paths and splits below are proposals for researcher approval under Issue #210. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/210) · [Current architecture](../../../ARCHITECTURE.md)

The baseline paths, timings and CSVs below are historical. The [execution migration](execution.md) records the first implementation checkpoint and live paths. See the [deformation checkpoint](deformation.md) for the next batch.

## What the inventory covers

The [module inventory and proposed path map](module-inventory.csv) gives one row per tracked Lean source, including the nested Native Post sources, full root, audit and benchmark entry points. It records physical lines and bytes, direct project and upstream imports, transitive module counts, project olean sizes, public and private declaration counts, leading public namespace prefixes and sample public declarations. The proposed destination and split columns are independent of the namespace columns. The role is the primary reading role, assigned from the subject and source evidence, with mixed/dependency exceptions below. Public counts mean compiler names other than private names and include generated declarations. Sample names are navigation aids, with no guarantee that every generated name is a supported public API. Audit is a command-only entry point. The benchmarks were extracted in separate environments because both declare main.

I instrumented a scratch file with the same environment and defining-module APIs as Audit and the atlas exporter. For each imported module I used the compiled module header's direct import array. The closure column includes both normal and meta import edges and excludes the module itself. I used the source imports for Audit. The graph union has 5,610 modules across the library/benchmark environments, including upstream tooling; 212 of these are tracked CRT sources and the tracked subgraph has 433 distinct edges. Declared imports express module reachability. They do not establish that a particular theorem uses a particular imported fact. The full Incidence declaration count was 11,298 including 1,966 private. Proof axioms are checked by the actual Audit target.

The [atlas pilot](https://github.com/barriecooper/lean-dependency-atlas/blob/main/atlas/research.json) is available and was inspected. Its reproducible [research exporter](https://github.com/barriecooper/lean-dependency-atlas/blob/main/atlas/research.sh) pins b88c06c and selects six roots across four polynomial-lift and degree modules, depth one and limit 26. I used its defining-module method and its polynomial-lift concept route as the reference for the transformation grouping. The pilot is declaration-level evidence for those selected roots. The fresh compiled graph supplies module-level coverage at this revision. A current full declaration-use graph and migration of the atlas itself remain separate work. [Pilot acceptance](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/11#issuecomment-7341406085)

The primary roles are 128 domain-theory modules, 22 reusable modules, 22 special-case research modules, 12 motivating examples, 11 regression controls, nine mixed modules, four worked applications, two benchmarks, one aggregate and one audit. In the Incidence compiler headers, 386 ordinary project import edges are exported. For example, AffineTransport re-exports ProductWitnessControls and Ramification re-exports ReplayControls. The proposals to narrow these paths therefore require checking both dependency reachability and downstream import visibility.

## Reading paths and proposed layout

| Reader's question | Start now | Proposed entry points |
| --- | --- | --- |
| What are the general objects and gluing laws? | [Syntax](../../../lean/Incidence/Syntax.lean), [pushouts](../../../lean/Incidence/Pushout.lean), [sections](../../../lean/Incidence/Sections.lean) | Foundations.Presentations, then Representations.Sections and Representations.Unfolding. Add examples by explicit import. |
| What do extensions and costs do in the analytic and algebraic models? | [Holomorphic sections](../../../lean/Incidence/HolomorphicSections.lean), [intrinsic cost](../../../lean/Incidence/IntrinsicCost.lean), [projective programs](../../../lean/Incidence/ProjectiveProductPrograms.lean) | Analytic.Sections/EML/MEL and Algebraic.Programs/Geometry/Deformation. Keep the exact connected gap, weighted charts and minimal witness results discoverable as research results. |
| Which constructions transport or forget structure? | [Polynomial lifts](../../../lean/Incidence/PolynomialLift.lean), [register quivers](../../../lean/Incidence/ProductWitnessQuiver.lean), [obstruction gluing](../../../lean/Incidence/ChartObstructionGluing.lean) | Transformations and Homological.Quivers, with a distinct research path for the diamond quotient and powered-chart Čech results. |
| Can I reuse the observer API or import a solver? | [Event observer](https://github.com/barriecooper/computational-representation-theory/blob/aa18703b1942fcaa0addc15cd14e9ba2833813b2/lean/Incidence/EventObserver.lean), [bounded SAT](../../../lean/Incidence/BoundedSAT.lean), [bounded TM0](../../../lean/Incidence/BoundedTM0.lean) | Execution.Observers, Boolean.Circuits/SAT/Affine, Machines.TM0/NativePost. An explicit Euclid example route stays Mathlib-free. |
| Where are the motivating examples and computed checks? | [Repeated squaring](../../../lean/Incidence/OperandDAGExamples.lean), [Euclid](https://github.com/barriecooper/computational-representation-theory/blob/aa18703b1942fcaa0addc15cd14e9ba2833813b2/lean/Incidence/EventExecutionExamples.lean), [native Post controls](../../../lean/Incidence/NativePost/PostConstructionControls.lean) | Examples for worked exposition, Controls for executable checks, Benchmarks for benchmark fixtures. The full audited root keeps its existing coverage. |

Keep Lake package incidence and the Incidence full root. Preserve declaration namespaces even where a path changes. Provide narrow leaves and small thematic roots with explicit dependency promises. A generic observer import should continue to have no Mathlib dependency. The audited full root can continue to expose all research dependencies and controls. During migration provide old-path imports where feasible, preserving visibility for downstream importers. Check those compatibility paths from same-pin downstream smoke tests. Retire any pre-release compatibility path only under a documented decision. Keep old immutable source links tied to the exact commits they cite.

### Mixed files and dependency exceptions

- ProductWitnessControls supplies general slot selection and variation lemmas but also constructs specific zero-product witnesses. ProductWitnessParameter, ProductWitnessAffineTransport, ProductWitnessRanks and ProductWitnessQuiver directly import it. Move only the generic helpers before claiming a narrow deformation aggregate.
- ProductWitnessRamification imports ProductWitnessReplayControls for J_readout_only, a general theorem for any tuple program and readout variation. Generic readout lemmas can move into the deformation layer. The transported-square controls belong alongside the replay examples.
- ProductWitnessReplayControls and ProductWitnessSquareFold import ProductWitnessQuiverControls. The latter contains the shared-square fixtures as well as numerical comparisons. Move fixtures with their required checked facts before narrowing these dependencies. The exact minimal witness ranks and the dimension of the powered-chart obstruction quotient are research results under explicit models.
- AffineRowCosts imports AffineRowCalibration. Calibration includes Row.linear, Row.affine and general summary semantics in addition to concrete matrix recovery. Preserve the general semantics in a narrow Boolean/Affine leaf. Affine summary and affine incidence share algebraic questions but have different computational tariffs.
- HolomorphicSections and MulExpLog mix reusable statements with results for particular domains or powers. The map marks conceptual split boundaries. Trace declaration users before moving proofs: for example, MELExponentialFiltration and MELMaximalDomains depend on MulExpLog. Keep maximal nonglobal witnesses and the exact connected gap under research with their existing hypotheses.
- DiamondRepresentation uses ProductWitnessQuiverSpecialization. WeightedChartPrograms uses KleinianA1Programs. Classify such checked constructions as required research interfaces where consumers actually need them. Extract a general interface only after identifying the precise used declarations. A directory move alone would keep these dependencies.
- EventErasureExamples is a worked cost comparison and a dependency of the benchmark. Isolate benchmark fixtures only after preserving charge and output. SATBenchmark and EventErasureBenchmark both provide main and remain separate executables.
- MELProductProgram and MELMultivariateProgram really do duplicate design across one versus many inputs. Both implement affine-form evaluation, a register-append program, span extension, finite scheduling and slot/gate counts. The former evaluates in Polynomial, the latter in MvPolynomial with Fin r inputs and degree proofs. A future consolidation needs a checked unary specialization preserving readouts, rank and charges. This comparison supplies a redesign candidate after the mechanical phases.

### Review and migration gates

1. Approve or revise the mapping and dependency exceptions. Apply mechanical moves and importer rewrites in topical batches once approved. Verify tracked source coverage recursively, both examples and theory, and preserve public declarations and import visibility.
2. Extract the smallest generic helpers from the mixed modules with an observed reverse dependency. Compare theorem types and assumptions by declaration name with attention to generated/private metadata. Test the concrete examples and benchmarks against prior semantics, including Post controls. Run the pinned full audit and hosted CI at each reviewed head.
3. Introduce narrow aggregate examples and measure before/after at unchanged pins. A useful first target is to eliminate example/control edges from the narrow deformation path while keeping the broad root and every executable control audited. For any revised path, compare closure count, warm goal readiness and fresh edit response against the same local VS Code probe and current range. Delay new packages or merging mathematically distinct abstractions until there is separate evidence and approval.
4. Update live source and import links, the statement maps, executable samples, attribution, and atlas path mapping. Preserve immutable citations. Hand the final successor back to the separate publication checks in Issue #206.

## Interactive performance

The repository pins Lean 4.36.0 and the Mathlib revision in its Lake manifest. These trials ran on Cloud Linux 6.18.64 x86-64 on AMD EPYC 9V74, with two effective CPUs, an 8 GiB shared memory limit and about 5 GiB of free overlay disk at setup. The Lean sources and pins match the verified publication checkpoint. I reused its built Lake tree and dependency cache. The earlier checkpoint's pinned clean project build took 10m 48.690s under concurrent work. Cache acquisition is a separate operation (`lake exe cache get`) and was outside this run. Filesystem cache state was uncontrolled.

### Batch compilation and closure

From `lean/`, I ran `lake env lean -DwarningAsError=true /path/to/BatchProbe.lean` with a file containing the selected import followed by `example : True := True.intro`. For source timings I replaced the probe path with the actual tracked source. Each trial started a new process. The table shows wall-clock seconds as median and range where three trials succeeded. Two observations are listed individually. The compiler-header closure counts exclude the target itself and include transitive imports of all kinds. Source times include imports, elaboration and any top-level commands. Batch times are a separate measure from InfoView. [Individual batch trials](batch-trials.csv)

| Import | Project / total transitive modules | Import probe (s) | Source probe (s) |
| --- | ---: | --- | --- |
| Incidence.EventObserver | 0 / 668 | 3.447 (2.755–8.307) | 4.092 (3.892–4.990) |
| Incidence.EventExecutionExamples | 2 / 670 | 3.006 (1.958–3.644) | 3.690 (2.994–4.745) |
| Incidence.Pushout | 1 / 2,400 | 5.828, 9.256 | 6.887 (4.777–7.038) |
| Incidence.HolomorphicSections | 1 / 4,626 | 9.573 (one completed trial) | 10.539, 29.005 |
| Incidence.PrincipalEMLLogDiskPower | 8 / 4,622 | 6.095 (4.419–10.225) | 4.879 (4.306–6.292) |
| Incidence.ChartObstructionGluing | 36 / 4,701 | 5.575 (3.273–6.272) | 7.412 (5.288–10.850) |
| Incidence.NativePost.PostConstructionControls | 33 / 2,711 | 6.841 (6.043–8.158) | 14.570 (11.656–14.629) |
| Incidence | 208 / 4,909 | 4.460 (2.914–4.767) | Aggregate |

Shared memory reached its limit and cgroup out-of-memory counters increased. One Pushout import exited with status 137. Two HolomorphicSections import attempts and one source attempt exited with status 137. The successful heavy runs are a shared-host baseline. Trials were grouped by module and overlapped other diagnostics, so the full-root median being lower than some narrow-import medians does not rank import performance. The closure counts do identify what each path can reach. The olean closures describe the dependency footprint, with no direct estimate of resident bytes. The Mathlib-free observer and Euclid paths provide a useful control against the broad imports. Native Post construction controls contain twelve `#eval` commands. In one strict run with `lake env lean -DwarningAsError=true -Dprofiler=true Incidence/NativePost/PostConstructionControls.lean`, the profiler reported 2.7s in import, 108ms in elaboration and 12.8s in interpretation. The two fuel-seven revisit commands took 4.99s and 3.70s in interpretation, and the fuel-six revisit took 2.48s. These workloads explain why reopening their owning source can cost more than loading the compiled module. Keep the controls in the full audit and isolate them from routine theory imports where dependency evidence permits. Existing olean reuse was confirmed for this checkout. Whether the researcher's workspace rebuilds dependencies still needs checking.

### Lean server proxy

I launched a new `lake env lean --server` for each trial over the prebuilt tree. Each probe imported one module and used the short proof below. I timed LSP `initialize`, then elapsed time from `textDocument/didOpen` to the first `textDocument/publishDiagnostics`, completion of `textDocument/waitForDiagnostics`, and a verified `$/lean/plainGoal` response on the `have` tactic. I sent `textDocument/didChange` with the outer goal changed to `True ∧ True` and the last line changed to `exact ⟨h, h⟩`. I waited for diagnostics and verified the changed goal. Trials entered the table after both goal checks passed and diagnostics contained no errors or warnings. VS Code startup, extension processing and the InfoView webview are outside the measurement. Earlier trial designs hit a goal-readiness race, an unused-tactic diagnostic and worker crashes under memory pressure. [Individual server trials](server-trials.csv)

```lean
import Incidence.EventObserver

example : True := by
  have h : True := True.intro
  exact h
```

| Warm project, fresh server | Trials | Initialize (s) | First diagnostics (s) | Completed diagnostics (s) | Goal after open (s) | Goal after edit (s) | Sampled process-tree RSS (MiB) |
| --- | ---: | --- | --- | --- | --- | --- | --- |
| Incidence.EventObserver | 3 | 2.020 (1.682–2.803) | 0.396 (0.288–0.440) | 2.192 (2.073–2.226) | 4.291 (2.571–5.031) | 0.211 (0.011–0.272) | 857 (848–915) |
| Incidence.EventExecutionExamples | 3 | 3.010 (2.796–3.436) | 0.390 (0.351–0.464) | 2.178 (2.136–2.217) | 3.776 (2.988–4.231) | 0.221 (0.211–0.264) | 866 (802–880) |
| Incidence.Pushout | 3 | 2.754 (0.895–3.409) | 0.338 (0.289–0.375) | 2.117 (2.083–2.169) | 6.064 (3.296–7.842) | 0.240 (0.216–0.246) | 1625 (1572–1637) |
| Incidence.HolomorphicSections | 3 | 0.831 (0.728–0.853) | 0.247 (0.236–0.247) | 2.050 (2.040–2.055) | 4.408 (4.292–4.938) | 0.208 (0.207–0.209) | 2493 (2487–2498) |
| Incidence.PrincipalEMLLogDiskPower | 3 | 0.692 (0.674–0.705) | 0.248 (0.242–0.254) | 2.044 (2.040–2.062) | 5.017 (4.723–5.225) | 0.208 (0.206–0.225) | 2498 (2488–2500) |
| Incidence.ChartObstructionGluing | 3 | 0.762 (0.631–0.915) | 0.254 (0.237–0.256) | 2.050 (2.040–2.053) | 4.724 (4.368–5.322) | 0.217 (0.215–0.223) | 2541 (2532–2558) |
| Incidence | 3 | 0.661 (0.636–0.863) | 0.240 (0.240–0.248) | 2.040 (2.038–2.048) | 4.781 (4.662–5.000) | 0.213 (0.206–0.217) | 2646 (2640–2659) |

The full root used a median of 2,646 MiB of sampled process-tree RSS versus 857 MiB for EventObserver. The corresponding median first goals were 4.781s and 4.291s, with overlapping trial ranges. Every module had a median edit-to-updated-goal time below 0.25s in this short proof. The diagnostic barrier contributes about two seconds to these open-to-goal measurements. RSS is a process-tree sum at the sample and can count shared pages twice. The initialization and first-goal ranges warrant repeated measurements before attributing delays to a specific import or tactic. The short proofs test import and goal-server costs. Editing tactics in a large source proof or reexecuting a control can add work that these probes do not exercise.

### Local integrity checks

With the retained build tree, `lake build` passed in 6.706s. With `lake env lean -DwarningAsError=true` the standalone `Audit.lean` passed in 10.360s, `SATBenchmark.lean` in 10.796s and `EventErasureBenchmark.lean` in 3.852s. The audit checked 11,298 declarations, including 1,966 private declarations, across 209 modules. Times include process startup and shared-machine load. These are incremental verification timings.

### Local VS Code comparison

1. Open the repository's `lean/` folder in VS Code. Record OS, CPU, RAM, free disk, Lean extension version and the time shown in Lean Output. Run `lake env lean --version` and record whether Lake had to fetch or build anything. Time `lake exe cache get` if needed and `lake build` separately before warm trials.
2. Use the disposable proof above for every import and put the cursor on the `have` tactic. Use the Lean extension's Restart File action between fresh-file trials. Time first diagnostics and the first visible correct goal separately. Make the same goal change and time the updated goal. Capture three trials and report median and range, along with peak memory and any restarts.
3. Test EventObserver and EventExecutionExamples, then Pushout, HolomorphicSections, PrincipalEMLLogDiskPower, ChartObstructionGluing and the full Incidence import. Open PostConstructionControls separately and compare editing before and after its executable commands. Check Lean Output for repeated build work or missing oleans. If a specific command dominates, profile a scratch copy with `set_option profiler true in` before that command.
4. For a candidate narrow import, require a smaller measured closure with the required declarations still available. Repeat the full versus narrow comparison at identical pins and cache state. Look for a repeatable first-goal improvement outside the measured trial spread, with edit latency within its previous range. Compare both a prebuilt scratch importer and the source that owns the proof. Keep the strict full-root audit as its own verification step.

## Display-math findings

The [repair list](rendering-fixes.csv) identifies each affected page, original opening line, and first line of its TeX. I sent all 98 baseline tracked Markdown pages to the GitHub Markdown API and compared source display blocks with its math payload, then typeset that payload with MathJax. The original output had 36 display and 4,953 inline payloads. Forty-nine dollar-delimited display blocks across 26 pages were absent or altered. A typical symptom is inline treatment or raw TeX in place of a display. Many open immediately after prose, such as the bound on deg P in the global MEL degree filtration, Log T in the bounded-strip note, and the weighted blow-up charts. A MathJax error count of zero had missed those blocks because they never reached the renderer.

For those blocks the patch used fenced math with blank lines at the prose boundaries, keeping the formula bodies. The repeat API pass emitted 85 display and 4,970 inline payloads, including 199 table formulas and 84 payloads containing bar notation. MathJax reported zero TeX errors. The previously documented gathered exponential-independence equation still picks up an extra leading space in its second row in GitHub's payload, with matching non-space glyphs and row count from the earlier rendering check.

Live visual verification remains separate. The Cloud browser received a signed-out GitHub 404 on the baseline private blob, so the actual page was inaccessible. The API plus SVG checks provide renderer evidence, with no claim about authenticated browser layout. In the PR branch's rendered file view, check these first:

- [Bounded-strip polynomials](../../mathematics/eml/bounded-strip-polynomials.md), Log T after the translated-strip argument and the derivative row below.
- [Blow-up charts](../../mathematics/incidence/blowup-product-transport.md), the two chart maps beside the sign-quotient discussion.
- [Block differential lifts](../../mathematics/transformations/block-differential-lifts.md), the displayed W and V formulas and the later degree bound.
- [Transformation statements](../../../lean/statements/transformations.md), the reciprocal/inverse matrix table. [EML statements](../../../lean/statements/eml.md), the disk-radius norm with two vertical bars.

For future edits, keep block fences on their own lines with blank surrounding prose. Compare raw source to the GitHub Preview pane, especially multiline equations and Markdown-sensitive table expressions. When scripting checks, compare the declared displays to the extracted math nodes before checking the typesetter's errors.
