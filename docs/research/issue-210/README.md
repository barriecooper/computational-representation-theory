# Lean layout and interactive diagnostics proposal

This proposal uses accepted main at aa18703b1942fcaa0addc15cd14e9ba2833813b2, the merge of PR #209. The publication checkpoint stays under Issue #206. This review changes documentation and display formatting. Paths and splits below are proposals for researcher approval under Issue #210. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/210) · [Current architecture](../../../ARCHITECTURE.md)

## What the inventory covers

The [module inventory and proposed path map](module-inventory.csv) gives one row per tracked Lean source, including the nested Native Post sources, full root, audit and benchmark entry points. It records physical lines and bytes, direct project and upstream imports, transitive module counts, project olean sizes, public and private declaration counts, leading public namespace prefixes and sample public declarations. The proposed destination and split columns are independent of the namespace columns. The role is the primary reading role, assigned from the subject and source evidence, with mixed/dependency exceptions below. Public counts mean compiler names other than private names and include generated declarations. Sample names are navigation aids, with no guarantee that every generated name is a supported public API. Audit is a command-only entry point. The benchmarks were extracted in separate environments because both declare main.

I instrumented a scratch file with the same environment and defining-module APIs as Audit and the atlas exporter. For each imported module I used the compiled module header's direct import array. The closure column includes both normal and meta import edges and excludes the module itself. I used the source imports for Audit. The graph union has 5,610 modules across the library/benchmark environments, including upstream tooling; 212 of these are tracked CRT sources and the tracked subgraph has 433 distinct edges. Declared imports express module reachability. They do not establish that a particular theorem uses a particular imported fact. The full Incidence declaration count was 11,298 including 1,966 private. Proof axioms are checked by the actual Audit target.

The [atlas pilot](https://github.com/barriecooper/lean-dependency-atlas/blob/main/atlas/research.json) is available and was inspected. Its reproducible [research exporter](https://github.com/barriecooper/lean-dependency-atlas/blob/main/atlas/research.sh) pins b88c06c and selects six roots across four polynomial-lift and degree modules, depth one and limit 26. I used its defining-module method and its polynomial-lift concept route as the reference for the transformation grouping. The pilot is declaration-level evidence for those selected roots. The fresh compiled graph supplies module-level coverage at this revision. A current full declaration-use graph and migration of the atlas itself remain separate work. [Pilot acceptance](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/11#issuecomment-7341406085)

## Reading paths and proposed layout

| Reader's question | Start now | Proposed entry points |
| --- | --- | --- |
| What are the general objects and gluing laws? | [Syntax](../../../lean/Incidence/Syntax.lean), [pushouts](../../../lean/Incidence/Pushout.lean), [sections](../../../lean/Incidence/Sections.lean) | Foundations.Presentations, then Representations.Sections and Representations.Unfolding. Add examples by explicit import. |
| What do extensions and costs do in the analytic and algebraic models? | [Holomorphic sections](../../../lean/Incidence/HolomorphicSections.lean), [intrinsic cost](../../../lean/Incidence/IntrinsicCost.lean), [projective programs](../../../lean/Incidence/ProjectiveProductPrograms.lean) | Analytic.Sections/EML/MEL and Algebraic.Programs/Geometry/Deformation. Keep the exact connected gap, weighted charts and minimal witness results discoverable as research results. |
| Which constructions transport or forget structure? | [Polynomial lifts](../../../lean/Incidence/PolynomialLift.lean), [register quivers](../../../lean/Incidence/ProductWitnessQuiver.lean), [obstruction gluing](../../../lean/Incidence/ChartObstructionGluing.lean) | Transformations and Homological.Quivers, with a distinct research path for the diamond quotient and powered-chart Čech results. |
| Can I reuse the observer API or import a solver? | [Event observer](../../../lean/Incidence/EventObserver.lean), [bounded SAT](../../../lean/Incidence/BoundedSAT.lean), [bounded TM0](../../../lean/Incidence/BoundedTM0.lean) | Execution.Observers, Boolean.Circuits/SAT/Affine, Machines.TM0/NativePost. An explicit Euclid example route stays Mathlib-free. |
| Where are the motivating examples and computed checks? | [Repeated squaring](../../../lean/Incidence/OperandDAGExamples.lean), [Euclid](../../../lean/Incidence/EventExecutionExamples.lean), [native Post controls](../../../lean/Incidence/NativePost/PostConstructionControls.lean) | Examples for worked exposition, Controls for executable checks, Benchmarks for benchmark fixtures. The full audited root keeps its existing coverage. |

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

From `lean/`, I ran `lake env lean -DwarningAsError=true /path/to/BatchProbe.lean` with a file containing the selected import followed by `example : True := True.intro`. For source timings I replaced the probe path with the actual tracked source. Each trial started a new process. The table shows wall-clock seconds as median and range where three trials succeeded. Two observations are listed individually. The compiler-header closure counts exclude the target itself and include transitive imports of all kinds. Source times include imports, elaboration and any top-level commands. Batch times are a separate measure from InfoView.

| Import | Project / total transitive modules | Import probe (s) | Source probe (s) |
| --- | ---: | --- | --- |
| Incidence.EventObserver | 0 / 668 | 3.447 (2.755–8.307) | 4.092 (3.892–4.990) |
| Incidence.EventExecutionExamples | 2 / 670 | 3.006 (1.958–3.644) | 3.690 (2.994–4.745) |
| Incidence.Pushout | 1 / 2,400 | 5.828, 9.256 | 6.887 (4.777–7.038) |
| Incidence.HolomorphicSections | 1 / 4,626 | 9.573 (one completed trial) | 10.539 (first completed trial) |
| Incidence.PrincipalEMLLogDiskPower | 8 / 4,622 | See measurement limits below | See measurement limits below |
| Incidence.ChartObstructionGluing | 36 / 4,701 | See measurement limits below | See measurement limits below |
| Incidence | 208 / 4,909 | See measurement limits below | Aggregate |

Shared memory reached its limit and cgroup out-of-memory counters increased. One Pushout import and the first HolomorphicSections import exited with status 137. Heavier runs and control measurements under that load do not establish a comparable baseline. The olean closures describe the dependency footprint, with no direct estimate of resident bytes. The Mathlib-free observer and Euclid paths provide a useful control against the broad imports. Native Post construction controls contain twelve `#eval` commands. Loading a built import and editing a source containing those commands exercise different work. Keep that distinction when comparing them. Existing olean reuse was confirmed for this checkout. Whether the researcher's workspace rebuilds dependencies still needs checking.

### Lean server proxy

I launched a new `lake env lean --server` for each trial over the prebuilt tree. Each probe used a single import and a short tactic proof with `skip` followed by `exact True.intro`. I timed the LSP `initialize` response, then `textDocument/didOpen` to first diagnostics, completion of diagnostic processing and a verified `$/lean/plainGoal` response at the tactic. I sent `textDocument/didChange` with the goal changed to `True ∧ True` and a corresponding proof and verified the changed goal after processing. These times cover the Lean server and worker with a diagnostic barrier. VS Code startup, extension processing and the InfoView webview are outside the measurements. The two tiny probes passed diagnostic checks in all three reported trials. Other attempts hit an unused-tactic diagnostic or worker crashes, so the heavy interactive paths remain unmeasured.

| Warm project, fresh server | Initialize (s) | First diagnostics (s) | Completed diagnostics (s) | Goal after open (s) | Goal after edit (s) | Sampled process-tree RSS (MiB) |
| --- | --- | --- | --- | --- | --- | --- |
| EventObserver | 3.785 (1.648–6.829) | 0.370 (0.316–0.385) | 2.164 (2.115–2.207) | 3.708 (2.782–8.288) | 0.231 (0.205–0.239) | 827 (818–928) |
| EventExecutionExamples | 1.148 (1.080–1.364) | 0.359 (0.286–0.399) | 2.047 (1.996–2.197) | 3.306 (2.000–3.908) | 0.205 (0.205–0.282) | 864 (839–914) |

RSS is a process-tree sum at the sample and can count shared pages twice. The wide initialization and first-goal ranges warrant repeated measurements before attributing a delay to a particular import or tactic. The two probes both update quickly once ready.

### Local VS Code comparison

1. Open the repository's `lean/` folder in VS Code. Record OS, CPU, RAM, free disk, Lean extension version and the time shown in Lean Output. Run `lake env lean --version` and record whether Lake had to fetch or build anything. Time `lake exe cache get` if needed and `lake build` separately before warm trials.
2. Use the same disposable proof for every import. For example, start with `example : True := by
  exact True.intro`, put the cursor at the tactic, then change the goal to `True ∧ True` with `exact ⟨True.intro, True.intro⟩`. Use the Lean extension's Restart File action between fresh-file trials. Time first diagnostics and the first visible correct goal separately, then the time until the edited goal appears. Capture three trials and report median and range, along with peak memory and any restarts.
3. Test EventObserver and EventExecutionExamples, then Pushout, HolomorphicSections, PrincipalEMLLogDiskPower, ChartObstructionGluing and the full Incidence import. Open PostConstructionControls separately and compare editing before and after its executable commands. Check Lean Output for repeated build work or missing oleans. If a specific command dominates, profile a scratch copy with `set_option profiler true in` before that command.
4. For a candidate narrow import, require a smaller measured closure with the required declarations still available. Repeat the full versus narrow comparison at identical pins and cache state. Look for a repeatable first-goal improvement outside the measured trial spread, with edit latency within its previous range. Compare both a prebuilt scratch importer and the source that owns the proof. Keep the strict full-root audit as its own verification step.

## Display-math findings

The [repair list](rendering-fixes.csv) identifies each affected page, original opening line, and first line of its TeX. I sent all 98 baseline tracked Markdown pages to the GitHub Markdown API and compared source display blocks with its math payload, then typeset that payload with MathJax. The original output had 36 display and 4,953 inline payloads. Forty-nine dollar-delimited display blocks across 26 pages were absent or altered. Many open immediately after prose, such as the bound on deg P in the global MEL degree filtration, Log T in the bounded-strip note, and the weighted blow-up charts. A MathJax error count of zero had missed those blocks because they never reached the renderer.

For those blocks the patch used fenced math with blank lines at the prose boundaries, keeping the formula bodies. The repeat API pass emitted 85 display and 4,970 inline payloads, including 199 table formulas and 84 payloads containing bar notation. MathJax reported zero TeX errors. The previously documented gathered exponential-independence equation still picks up an extra leading space in its second row in GitHub's payload, with matching non-space glyphs and row count from the earlier rendering check.

Live visual verification remains separate. The Cloud browser received a signed-out GitHub 404 on the baseline private blob, so the actual page was inaccessible. The API plus SVG checks provide renderer evidence, with no claim about authenticated browser layout. In the PR branch's rendered file view, check these first:

- [Bounded-strip polynomials](../../mathematics/eml/bounded-strip-polynomials.md), Log T after the translated-strip argument and the derivative row below.
- [Blow-up charts](../../mathematics/incidence/blowup-product-transport.md), the two chart maps beside the sign-quotient discussion.
- [Block differential lifts](../../mathematics/transformations/block-differential-lifts.md), the displayed W and V formulas and the later degree bound.
- [Transformation statements](../../../lean/statements/transformations.md), the reciprocal/inverse matrix table. [EML statements](../../../lean/statements/eml.md), the disk-radius norm with two vertical bars.

For future edits, keep block fences on their own lines with blank surrounding prose. Compare raw source to the GitHub Preview pane, especially multiline equations and Markdown-sensitive table expressions. When scripting checks, compare the declared displays to the extracted math nodes before checking the typesetter's errors.
