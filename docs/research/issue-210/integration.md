# CRT integration and verification

The [mathematics overview](../../mathematics/overview.md) is the first reading link from the repository home. The [worked guide](../../mathematics/README.md) follows examples across topics and gives each conclusion its model and scope. The [Lean statement index](../../../lean/statements/README.md) and [live module map](live-module-map.csv) serve detailed lookup. The guide starts with mathematical questions and computations. Generated API indexes and an external documentation service are unnecessary for that route. [Researcher approval](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7546693222)

## Accepted revision chain

The publication checkpoint began at `aa18703b1942fcaa0addc15cd14e9ba2833813b2`. The assessment merge `dec3e56` left the Lean tree identical. The integration base is `67de9d9cc519c3e5dd3eea15826dc67de2f60f9b`. Each row below was checked against Git's first and second merge parents, tree equality between the reviewed head and merge result, and the successful hosted run selected by the exact head SHA.

| PR | Reviewed head | Accepted merge | Exact-head Lean verification |
| --- | --- | --- | --- |
| #212 | `75a30c87c76d` | `53f0a8f9336d` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48162633879) |
| #213 | `37431eb03319` | `529647b396bc` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48167552553) |
| #214 | `061e3a7c7cba` | `f24988d5bd2e` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48178054607) |
| #215 | `242d8ca474cc` | `2daa65bed735` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48186192777) |
| #216 | `bcf5b68b04df` | `c40849863163` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48190866326) |
| #217 | `d20cb6328c25` | `de49d1c48450` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48247347452) |
| #218 | `70c862a76d7d` | `67de9d9cc519` | [Passed](https://github.com/barriecooper/computational-representation-theory/actions/runs/48262541407) |

The checkpoint comparisons cover source moves and explicit import and control edits, declaration identity and ownership, types and binder labels, bodies of definitions, visibility and import flags at their stated scopes. They track compiler effects separately. The deformation split introduced a numbered proof artifact. The analytic split recorded generated owner changes and a kernel-equivalent matcher-dependent body. The foundations split recorded generated metadata relocations and compared 11,300 declarations and 3,871 bodies. The machine split retired six lazy private matcher artifacts, added nine artifacts and identified six regenerated private proof types. Its allowlist used kernel definitional equality for 34 types and eight bodies. Source identity and the compiled comparisons are the preservation evidence. The records make no claim of a formal semantic equivalence of two entire libraries. This integration changes zero Lean files. [Execution](execution.md) · [Deformation](deformation.md) · [Root](crt-root.md) · [Algebraic](algebraic.md) · [Analytic](analytic.md) · [Foundations](foundations.md) · [Machines](machines.md)

## Roles, provenance and dependency edges

The index accounts for all 250 tracked Lean sources, including 247 library modules, the audit and two benchmark entry points. Module names identify import paths. Names such as `Incidence.BooleanCircuit.Circuit.equisatisfiable` remain declaration names. The residual mixed files are labelled explicitly. `ParameterFamilies` combines general first jets and named lifts or obstructions. `EventErasureExamples` supplies an example and the actual countdown fixtures and tariffs imported by the benchmark. The maximal-domain and extension modules use general comparison lemmas interleaved with the specific slit, power and winding constructions. Those dependencies have evidence and dedicated reading routes, and this integration leaves their code in place.

Legitimate cross-topic edges include deformation quivers using presentation contraction, Diamond results consuming coefficient specialization, polynomial gluing connecting sections to algebraic readouts, and Native Post using the Boolean and TM0 semantics. The six atlas roots were resolved through their present compiled owners and live source paths. The historical atlas export keeps its original producer pin and historical source links. The source-provenance delta changes the live destinations of the credited observer port. The NOTICE, Apache-2.0 license, citation metadata and archived Frontier sources agree with the Issue #206 baseline. [Current and historical atlas instructions](crt-root.md) · [Source provenance](../../contributing/source-provenance.md)

## Direct holomorphic-section editor probe

The same-pin predecessor was `2daa65bed735a38ba9af94c7d1f5e50b83e5a20c`, with `CRT/HolomorphicSections.lean`. The successor was the accepted integration base, with `CRT/Analytic/Sections.lean`. For each of three samples per side, I started `lake env lean --server` with built artifacts, opened the actual source, waited for diagnostics and requested the transport theorem's goal. I wrapped its final `exact (congrFun hp (s x)).trans (hs.2 hx)` in a one-branch `first` and requested the goal at the preceding tactic. All six samples provided equal goals before and after the edit and zero warnings or errors.

| Source | Open to goal, s | Edit to goal, s | Sampled process-tree RSS, MiB |
| --- | ---: | ---: | ---: |
| Predecessor | 4.95 (4.92–5.02) | 0.71 (0.70–0.71) | 1,899 (1,875–1,908) |
| Successor | 3.49 (3.39–3.79) | 0.22 (0.22–0.27) | 1,578 (1,568–1,598) |

The table gives medians and ranges. The split also reduces source size, OS cache residency was uncontrolled, and RSS is a single post-edit sample. The foundations checkpoint's worked composition and column probes and the machine checkpoint's circuit schedule show similar reductions under their tested conditions. The TM0 and affine row trials overlap. Opening a construction control source runs its twelve `#eval` commands. Loading its compiled module does not run them, and the theory entry point keeps the fixture and control modules out of its closure. [Holomorphic observations](integration-source-trials.csv) · [Construction measurements](machines.md#verification)

## Pinned local checks

The retained toolchain and upstream cache were available. The replay build took 2.184s. The audit took 4.991s and checked 11,303 declarations, including 1,966 private, across 247 modules. The strict SAT and event-erasure benchmark source checks took 2.432s and 1.122s.

Run the [standard pinned commands](../../../lean/README.md#reproduce-the-verification) from `lean/`. The following standalone sources were checked with `lake env lean -DwarningAsError=true <file>`.

| Source under `CRT/` | Time, s |
| --- | ---: |
| `Examples/Representations/Unfolding/OperandDAGExamples.lean` | 2.050 |
| `Examples/Foundations/Presentations/CompositionExample.lean` | 2.290 |
| `Analytic/MEL/Results/PowerEight.lean` | 2.794 |
| `Homological/Quivers/Results/Diamond/QuotientHomology.lean` | 9.079 |
| `Algebraic/Geometry/Results/ChartObstructionCech.lean` | 3.703 |
| `Controls/SAT/Bounded.lean` | 1.702 |
| `Controls/Machines/TM0.lean` | 1.529 |
| `Controls/Machines/NativePost/Construction.lean` | 4.284 |

The live atlas selector check took 2.716s. `lake build eventerasebench` took 0.770s and `.lake/build/bin/eventerasebench --occurrence-counter` took 0.078s. All 36 occurrence rows and 12 construction records matched their accepted non-timing fields. A separate same-pin Lake project checked generic sections, circuits, Tseitin, affine rows, machines and the full root. It exercised notation, simp, named arguments, downstream instances and selected absence checks. Path consumer setup took 2.033s with the retained upstream cache. The six probes took 2.527s, 1.399s, 1.424s, 1.868s, 1.455s and 2.491s in that order. The PR records the exact Git revision and Git consumer timings.

## Researcher rendering and editor checks

The local link checker covered all tracked Markdown, including Lean line references and immutable source-tree links. GitHub's authenticated Markdown API and MathJax checked 506 formulas across the chosen overview, guide and existing formula-heavy pages, including 25 in table cells. This was an HTML and TeX proxy. The Cloud browser timed out opening GitHub, and VS Code was unavailable on this desktop.

1. While signed in, open the exact PR head's [mathematical overview](../../mathematics/overview.md) through the root README. Check that the first link opens the overview and its table stays legible at a narrow window width. Continue to the worked guide. In the guide, check the shared-square exponents, the MEL formula $\exp(8L(z))$, and the SAT clause $(a\lor b)\land(\neg b\lor c)$.
2. Open the [powered-chart calculation](../../mathematics/incidence/powered-chart-obstruction-gluing.md#the-induced-transition-on-obstruction-classes) and the [implicit-lift examples](../../mathematics/transformations/regular-implicit-differential-presentations.md). Check the Laurent transition display, reciprocals and expressions inside table cells.
3. On a checkout of the reviewed head, run `cd lean && lake build` and open that folder in VS Code with the Lean 4 extension. Open `CRT/Analytic/Sections.lean` and put the cursor at `intro x hx` in `IsHolomorphicSection.transport`. Confirm InfoView shows the transport goal. Wrap the immediately following `exact` tactic with `first |`, check diagnostics and the preceding goal again, then undo the edit. Compare a compiled `import CRT.Controls.Machines.NativePost.Construction` with opening the control source if source responsiveness needs investigation.

Publication decisions and detailed disclosure evidence remain in the private Issue #206 review. Integration verification and researcher acceptance identify a candidate. Publication is a separate decision.
