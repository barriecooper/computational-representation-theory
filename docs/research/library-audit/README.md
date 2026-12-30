# Which part of CRT should I import?

**Library audit, 30 December 2026** · [Issue #479](https://github.com/barriecooper/computational-representation-theory/issues/479) · [Source at 118c567d042ad4af767c1e6f90014f50e055ff65](https://github.com/barriecooper/computational-representation-theory/tree/118c567d042ad4af767c1e6f90014f50e055ff65)

**Make the questions searchable first. Then try extracting the two replay bounds.** Two existing proofs need those bounds, and neither needs the six-vertex example to state the inequality. The largest reduction I tested is elsewhere. The rational cycle solver now brings in 80 CRT modules. Its definition and residual proof elaborated with a base of 11. In contrast, the purchase theorem already has a focused entry point. A reader looking under execution observers can miss it entirely.

This is a recommendation for review. No library, index, build or release changes are proposed for adoption in this PR. [Reproduce the measurements](#reproduction) or [review the first migration](#a-bounded-first-migration).

## Start with a decision

Suppose a supplier offers either individual signs or a noisy product. With five units and **one read on average**, can a free random choice change my purchase when disagreement is half as likely as agreement?

1. Look for [expected reads](../../mathematics/incidence/stopped-risk.md#what-five-units-buy). Buy once before observation. A single package costs three, emission costs one and each executed query costs one. Both packages together cost six. The supplier provides the noisy bit. Error is squared loss with five allowed codes. The lottery is independent of the state and stays within the purchase.
2. Follow [the statement and reader](../../../lean/statements/incidence.md#stopped-innovations-and-expected-reads). Use `import CRT.Algebraic.Observation.TiltDecision`. The module tells Lean what to load. The name to search for in the reference is **Incidence.Transcript.Parity.Tilt.decision**. Its [hypothesis](../../../lean/CRT/Algebraic/Observation/TiltDecision.lean#L48-L55) is at least two target signs. Supply the tilt, reader policy and purchase. The six-sign `switch` alone cannot answer this question.
3. In [the new client](client/Choice.lean.in), odds 1/2 give error probability 1/3. The conditional mean has magnitude 1/3. Returning half the sign saves 1/12 relative to returning zero. A full scan lottery saves 1/n for n target signs. At twelve signs either single purchase wins. At eight only fine wins. Removing the seed at eight leaves only noisy. The proof quantifies over every purchase and discharges the sign-count premise. This tests a different width and law from [the earlier client](https://github.com/barriecooper/computational-representation-theory/issues/474#issuecomment-8216137401).
4. Inspect [the evidence](../../evidence/README.md#reproduce-the-sensor-decisions) for what was independently run on six signs. The changed-input conclusions here come from Lean. The six-sign Python checks do not test them.

### How easy was that route to find?

These were implementer trials. I knew the replay and sensor leads from [the design review](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8223544682) and the earlier guide work. I chose the supplied SAT tree as a contrast before consulting the index. No independent reader was contacted. I searched the architecture, Lean README, statement pages and module text first, then followed successful routes to declarations and tried removing imports.

| Question | Search and false lead | Usable route and boundary |
|---|---|---|
| How much work and storage must replay use? | `pebbl` missed. `recomput\|replay` as an extended regular expression matched 47 CRT files. The architecture points to coefficient replay, which concerns lifts. | [Forest replay](../../mathematics/incidence/forest-repair.md#replay-and-simulation) leads to ReplayFrontier for lower bounds or ReplaySearch for a minimum-work plan. Both use `Incidence.RootedPorts.Replay`. |
| What can the buyer afford? | `afford\|expected quer` matched 12 modules. `read budget\|expected reads` narrowed that to two, including ExpectedReads. Neither the observation law nor a purchase appears as a question in the [index](../../../lean/statements/README.md#find-a-result-by-question). | [The guide](../../README.md) through the [overview](../../mathematics/overview.md#which-sensor-should-we-buy) gets to the right model. ExpectedReads proves fine-reader prices. CodedSensor adds noisy codes. TiltDecision actually compares purchases. |
| Given a decomposition of width three, how many pair and bit tests? | `treewidth` and `tree decomposition\|bag size` missed in both search corpora. [Architecture](../../../ARCHITECTURE.md#choose-an-import) offers SAT.Bounded.Core. [Bounded-interface SAT](../../../lean/statements/boolean-sat.md#bounded-interface-sat-and-semantic-summaries) points toward the tree and observed counts. | [Cost](../../../lean/CRT/SAT/Bounded/Cost.lean#L86-L90) owns `Incidence.BoundedSAT.Tree.work_bounds`. [Width](client/Width.lean.in) adds the pair and bit upper bounds to get 256 times the edge count. This is a bound for the supplied tree with width at most three. Finding a tree, validating its semantics and measuring time are separate. |

Search counts use case-insensitive matching in file contents, one hit per file. For example, from the repository root at the baseline run

```sh
git grep -ilE 'recomput|replay' -- 'lean/CRT/*.lean'
git grep -ilE 'treewidth' -- ARCHITECTURE.md lean/README.md 'lean/statements/*.md'
```

### Four changed-input clients

Each file imported one module. The failed column is a separate test of the same qualified name with a different import. A failed probe establishes a missing name at this pin. It cannot establish a unique smallest import.

| Client | Import after CRT. | CRT / upstream | Failed narrower probe, CRT / upstream | Warm elaboration |
|---|---|---:|---|---:|
| [Replay](client/Replay.lean.in) | Examples.Representations.Unfolding.ReplayFrontier | 14 / 2650 | Execution.Observers.ReplaySearch, 12 / 2650 | 5.44 s |
| [Choice](client/Choice.lean.in) | Algebraic.Observation.TiltDecision | 21 / 4630 | Algebraic.Observation.CodedSensor, 20 / 4630 | 7.73 s |
| [Width](client/Width.lean.in) | SAT.Bounded.Cost | 11 / 2649 | SAT.Bounded.Core, 10 / 2649 | 4.99 s |
| [Affine](client/Affine.lean.in) | Examples.Complexity.ErrorIteration | 23 / 3402 | Execution.Atlases.ErrorPropagation, 22 / 3402 | 6.66 s |

Each pair counts distinct modules in the inclusive import closure, separated at the CRT boundary. One run per file on the same machine, including Lake startup and Lean elaboration with compatible compiled inputs. The four successes and four required name failures took 53.94 s together. No cold build, solver execution time or comparative speedup follows. SAT.Bounded.Observers also carries Cost (14 / 2649). Use it for observed execution. SensorChoice (12 / 4630) covers a different charge, the longest path.

## What is in the aggregate?

| Measure | [#385](https://github.com/barriecooper/computational-representation-theory/issues/385) at 53e9a64 | This audit |
|---|---:|---:|
| Tracked modules below lean/CRT | 707 | 1046 |
| Direct imports in CRT.lean | 463 | 770 |
| Internal directed edges excluding aggregate, modes collapsed | 1078 | 1535 |
| Modules with no client below the root | 162 | 216 |
| Examples / Controls by directory | 59 / 16 | 65 / 16 |
| Direct edges from elsewhere below root into Examples | 3 | 3 |
| Modules elsewhere below root reaching any example | 35 | 5 |

The historical column is a fresh source recount. The [aggregate](../../../lean/CRT.lean) reaches **all 1,047 modules including itself**, even along public edges alone. Every module without a body client must be imported by the aggregate. Those 216 suffice for reachability in this acyclic graph. Reducing the root to those imports could change exports and compilation order without reducing its transitive source count.

- **Actual imports.** Body files declare 1,484 public, 67 meta and four ordinary internal import records. Multiple phases can name the same target. Including external imports gives 1,749 public, 76 meta, 101 ordinary and one ordinary `import all`. The last requests additional data from Std.Sat.CNF.Sat. Keep that flag separate from public re-export. The extractor checks the flags as well as the names.
- **Visibility.** In 24 body modules the public closure differs from the all-edge closure. For instance [MinorLimit](../../../lean/CRT/Algebraic/Deformation/Lifting/MinorLimit.lean) imports WordCoordinates privately. That module accounts for a difference in 21 closures. Module reachability alone cannot decide whether notation, instances or individual declarations are available to a particular consumer.
- **Upstream.** The root has 185 distinct explicit external targets across the CRT closure. Recursing through compiled headers including implicit Init gives 5,270 non-CRT modules. Their name roots include Mathlib 3,254, Lean 833, Init 668, Std 221, Aesop 132 and Batteries 75. These name prefixes can differ from package boundaries. [Lake pins](../../../lean/lake-manifest.json) identify actual dependencies. Jobs can cover many facets of a module. This audit measures no fresh Lake job count.
- **Coverage.** The tracked paths, aggregate closure and compiled CRT module set agree. Direct elaboration of [Audit](../../../lean/Audit.lean) with compatible artifacts checked transitive axioms for 31,434 declarations including 5,645 private across 1,047 modules under the existing three-axiom policy. The full generated inventory at 3870522 has the same module set and 13,830 indexed entries. The Lean trees compare equal. That inventory measures [generated declaration pages and anchors](../../../Explorations/reference.py#L19-L46), a different population from the audit. The live inventory request returned HTTP 403. I make no claim about the deployed site at 118c567.
- **Reverse dependencies.** Excluding the owner and aggregate, Analytic.MEL.ExponentialFiltration reaches 465 downstream modules through just two direct clients. Representations.Sections.IntrinsicCost has nine body clients and 297 downstream users. The largest body closure is Algebraic.Deformation.OrbitCorrection at 155. For build experiments compare full names at the pinned SHA. These counts identify exposure to a change, with no assumption every downstream job reruns.

### Why crossing counts can mislead

Treat Examples and Controls as directory names first. Excluding CRT itself, there are 80 edges from Examples into the rest of the library outside both directories, 62 from Controls into that rest and one from Controls into Examples. The latter is the circuit fixture used by [Controls.SAT.Bounded](../../../lean/CRT/Controls/SAT/Bounded.lean). No body edge from outside Controls enters that directory. In the opposite direction the following three edges from outside both directories explain all five exposed modules.

1. **Compatibility.** [WeightedCycle](../../../lean/CRT/Algebraic/Affine/WeightedCycle.lean) imports RestrictedOverlap. It owns zero constants and has zero body clients today, down from 45 downstream users at #385. [#432](https://github.com/barriecooper/computational-representation-theory/pull/432) moved the working interface. Use [GraphPatch](../../../lean/CRT/Algebraic/Affine/GraphPatch.lean) for marked sections, [RestrictedMatching](../../../lean/CRT/Algebraic/Affine/RestrictedMatching.lean) for the correction quotient and [CycleMatching](../../../lean/CRT/Algebraic/Affine/CycleMatching.lean#L58-L73) for the total of the connecting class. Their CRT closures are 27, 29 and 32. For positive real edge lengths, [Cycle.weighted_repair_iff](../../../lean/CRT/Algebraic/Affine/WeightedRepair.lean#L56-L61) needs only 14 via WeightedRepair, compared with 35 via the old entry. Keep the forwarding module. Removing it would break an import with no saving for existing body clients.
2. **A mathematical model.** [OrbitSignals](../../../lean/CRT/Algebraic/Deformation/OrbitSignals.lean#L59-L119) really uses SquareForest.Label, base and rules. The ordered ports reach the absorbing copy. Reading all multiplication vertices is a different observer. The identity in `Incidence.Extension.Orbit.reads` depends on the marked point and gain encoding. OrbitExtension uses the same forest and OrbitCorrection uses the staged result. Dropping the forest edge on paper would remove 45 CRT modules from OrbitSignals but leave 5,118 upstream modules and an untypeable witness. Reject that cut. Keep the model together unless another application needs the bare action.
3. **A control in a theory directory.** [ChargedControls](../../../lean/CRT/Representations/Feedback/ChargedControls.lean#L47-L98) uses EventErasureExamples for an actual packet and countdown. At width five `balanced` gives equality for the scalar request. At eight `savings` distinguishes charges 14 and 11. Changing the request in `lost` detects missing entries. The complex branch example in the same file separates equal readout from legal continuation. These exercise the same equivalence test. The module has no body clients. Import ChargedRunner alone for the generic interface (one CRT module) and leave the controls intact.

## Where the mathematics lives

I screened all 65 Examples modules by imports, declaration names and consumers, then read selected statements and proofs. This placement assessment is a triage. Universal parameters inside an example can quantify over the sizes of one fixed network family. That is different from quantifying over every network with a stated interface.

| Area below CRT.Examples | Files | Treatment |
|---|---:|---|
| Algebraic.Programs, Analytic.EML, Boolean | 8 | Keep the filtered-span, power, differential, scaling and circuit witnesses near their controls. The circuit examples also supply a real SAT test. |
| Complexity | 13 | Separate the general affine recurrence below. FinitePivots, PivotCover and ShiftedPivots study a particular chart language. Preserve that family and its negative cases together. |
| Execution including the index | 3 | Keep the event packet and Euclid as worked applications. Make the checked Euclid algorithm findable by name. |
| Feedback | 13 | Follow the toggle example through continuation, preview, monitoring and service. Its guarantees depend on tagged steps and licences. Keep that chain separate from generic charged runners. |
| Foundations.Presentations | 10 | Extract the rational cycle solve. Keep parallel-mark incompatibility, failed gluing and the filled triangle as controls. |
| Lifting | 1 | CoefficientControls tests cancellation in a specific program. |
| Representations.Unfolding | 17 | Separate replay inequalities and the star family from the six-vertex calculation. SquareForest, NestedSquare and the gain cycle supply actual models for distinct parameter and storage policies. |

### Three extraction tests

All three used unmodified declaration bodies in disposable files. Numbers below include the proposed new module. They estimate module counts **for a new client**. Compatibility imports can grow.

**Replay.** [ReplayFrontier](../../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean#L90-L176) sandwiches general bounds between a six-vertex lower certificate and a matching plan. For a type with decidable equality, a rooted port system P and a valid plan from bank a to bank t inside allowed vertices s, `Incidence.RootedPorts.Replay.volume` bounds the terminal count by the initial count plus work and by the larger of the initial count and peak. Peak counts allocation before deletion. For v in t but absent from a, `first_use` needs only a subset of the **distinct** parents. They must coexist just before v is allocated. Their count plus one bounds both peak and initial count plus work from below. Repeating one input port twice does not buy a second parent.

The [new proof](client/Replay.lean.in) combines those bounds with four parents and at most two prepaid values. The star test supplies a nonempty family of plans at the exact boundary, with eight sources and two copies of one output. [ReplayChecks](../../../lean/CRT/Examples/Representations/Unfolding/ReplayChecks.lean) is a separate concrete graph. The bounds elaborated over [Recompute](../../../lean/CRT/Execution/Observers/Recompute.lean#L41-L61) alone. The star definitions and theorem then elaborated over the bounds, and the client passed through that second module. Estimated entry sizes are 12 and 13 respectively, versus 14 today. The general bounds avoid three upstream modules. The important gain is a generic interface unencumbered by a particular network.

**Rational repair.** [CycleComparison](../../../lean/CRT/Examples/Foundations/Presentations/CycleComparison.lean#L60-L83) mixes normalized real bounds, a topological escape argument and an executable rational solver. `Incidence.AffineGraph.Cycle.solveRational_residual` applies for any natural n and rational edge data on the cycle with n+1 edges. Subtracting the mean gives total zero. [Cycle.potential_exact](../../../lean/CRT/Algebraic/Affine/CycleCorrection.lean#L81-L105) integrates that adjusted cochain. The residual on every edge is exactly the returned mean. This does not price rational arithmetic or prove an implementation of weighted real minimization.

The definition and proof passed over CycleCorrection alone. A proposed RationalCycle entry drops 80 → 12 CRT and 4,658 → 3,524 upstream modules. The current `rational_control` checks a three-edge spike and still needs `spike` from CycleMatching. Keep that control downstream. No body client currently imports CycleComparison. This is a strong candidate for a new consumer, with no observed rebuild benefit for existing ones.

**A scalar readout outside Examples.** The largest closure contains [Sequence.scalarChart](../../../lean/CRT/Algebraic/Deformation/OrbitCorrection.lean#L16-L26). Over a field, take a two-generator extension sequence and a surjective scalar functional on linear corrections whose kernel equals the sum of the two homogeneous kernels. The quotient is then linearly equivalent to the field. Its proof uses the kernel identity and quotient isomorphism. Neither the complex pencil nor a square forest occurs in the hypotheses. It elaborated over Algebraic.Deformation.SharedCorrection (77 CRT, 5,110 upstream). A separate leaf would be 78 instead of 155, saving just eight upstream modules. The concrete `Pencil.coordinate` and `Orbit.tied_value` still need the model and its transport. Wait for another use of the scalar interface.

**A useful non-saving.** [ErrorIteration](../../../lean/CRT/Examples/Complexity/ErrorIteration.lean#L11-L79) owns `Incidence.AtlasDispatch.ErrorPropagation.iterate_trace`, `iterate_cost` and `iterate_formula`. The first two repeat the same valid rational stage, charging three per step. The geometric formula requires scale different from one. Expansion and contraction are special runs. The [client](client/Affine.lean.in) uses scale −1 and bias 6, returning 7 after every even number of steps from 7. A new leaf over ErrorPropagation still costs 23 CRT modules and 3,402 upstream. Index the recurrence. Do not promise a cost saving from moving it.

## Shared mechanisms and false friends

- **Two lifts of one value.** [Correction.difference](../../../lean/CRT/Algebraic/Deformation/Correction.lean#L163-L173) quotients the difference of two individual lifts by the sum of the homogeneous kernels. [Sequence.location_zero](../../../lean/CRT/Algebraic/Deformation/SharedCorrection.lean#L108-L126) uses individual feasibility to detect a common section. [DiagonalCorrection](../../../lean/CRT/Algebraic/Deformation/DiagonalCorrection.lean#L20-L44) restricts to equal readings. For binary maps A and C, [RowGap.binary_apply](../../../lean/CRT/Boolean/Quadratic/CorrectionGap.lean#L20-L38) sends a representative with Ax = Cy to the class of x−y. The explicit conversion uses subtraction equal to addition. This is an implemented bridge from #385's proposal, including its restriction. Diagonal tests need not see the entire correction space.
- **A different SharedCorrection.** [The analytic result](../../../lean/CRT/Analytic/EML/Results/SharedCorrection.lean#L63-L94) gives an opportunity for a short comparison while keeping their modules separate. At positive order with lower coefficients fixed, the two safe germs at one ask for a common scalar a with outputs exp(1) times a and −a. Thus individually attainable increments exp(1) and zero fail jointly. In the two-equation formulation these maps have zero kernels, so comparing the lifts a = 1 and a = 0 detects the failure immediately. This last interpretation is a paper observation. The reduction from analytic compositions uses safety and derivatives, which linear algebra alone cannot supply. Matching file stems would miss both the possible comparison and its limit.
- **An extraction already done.** [PenaltyRelation](../../../lean/CRT/Algebraic/Deformation/Lifting/PenaltyRelation.lean#L183-L191) factors the corrected-graph argument identified in #385. In a finite-dimensional real inner product space take symmetric B and A. Require each constrained point p to lift to the graph of A as p plus c times L(p). The pointwise estimate allows a function L. The [uniform estimate](../../../lean/CRT/Algebraic/Deformation/Lifting/PenaltyRelation.lean#L248-L254) assumes a continuous linear map. [KernelPenalty](../../../lean/CRT/Algebraic/Deformation/Lifting/KernelPenalty.lean#L57-L70) supplies an inverse correction for a symmetric penalty and nonzero parameter. Keep both adapters. A common estimate does not make their conditioning constants equal.
- **An attainment pattern worth sharing in exposition.** [TimeExpansion.SharedRunner.Minimum](../../../lean/CRT/Representations/Feedback/SharedRunner.lean#L45-L49) and [ChargedRunner.Minimum](../../../lean/CRT/Representations/Feedback/Retained.lean#L27-L39) both say a feasible cost is attained and no feasible witness is cheaper. One prices a runner and witness pair. Equality of joint and separate prices additionally needs the bank accounting law and a common runner. The other minimizes cardinality over eligible covering sets closed under successful transitions. The finite lottery problem minimizes expected loss subject to a budget. An empty feasible set has no attained minimum in any of these readings. Use an `IsLeast` view when comparing conclusions. Do not identify the feasible sets or add a dependency between these developments solely to share a conjunction.

## What if the executable answer is wrong?

| Computation | What is actually established | Consequence of an incorrect run |
|---|---|---|
| [Replay.shortest](../../../lean/CRT/Execution/Observers/ReplaySearch.lean#L254-L266) for a linearly ordered vertex type, finite allowed set, peak budget and exact final bank | Starting empty, `shortest_spec` rules out every feasible plan on none. For some plan it proves validity, the peak cap and least length among all feasible plans. Search uses the finite subset bound. [The six-vertex frontier](../../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean#L184-L191) separately gives the two minimal work/peak pairs (7,3) and (6,4). | A bad [timing harness](../../evidence/2026-12-16-forest-jets.md) loses the run or its timing evidence. The checked specification and independent frontier remain. Checking `valid` and `high` on a supplied plan gives feasibility alone. Minimum work also leaves open peak among ties. |
| [Six-sign comparison](../../../Explorations/Sensors.html#proof) | Lean proves prices for the stated trees and laws. [Completion cost](../../../lean/CRT/Algebraic/Observation/Completion.lean#L79) charges at least n times completion probability. [ExpectedReads](../../../lean/CRT/Algebraic/Observation/ExpectedReads.lean#L50-L90) proves the fixed and lottery prices. TiltDecision compares those with the coded sensor. The real-valued definitions are noncomputable. | The Python optimizers are independent finite controls. A wrong optimizer loses the cross-check. A wrong [JavaScript comparison](../../../Explorations/sensors.js#L16-L33) loses the displayed result. It enumerates five codes for the noisy sign and inserts the fine risks by rule. It does not search all fine trees. Neither implementation is certified by the purchase theorem. |
| [Six-query design](../../../lean/CRT/Algebraic/Observation/SixOptimum.lean#L163-L170) | `globalOptimum` proves existence of a matching triple and an attained least risk over six fixed queries and arbitrary decoders with the displayed parameters. [The design script](../../mathematics/incidence/integer-step.js) also handles other counts and interval comparisons. | A wrong script loses those computed controls. It cannot undo the six-query theorem. An unseparated interval is not a proof of a tie. General design regimes retain their [paper scope](../../mathematics/incidence/witness-coefficient-tangents.md#when-should-the-sample-locations-move). |
| [Fixed-pin guard](../../mathematics/incidence/guard-check.py#L99-L126) | Five bounded local searches produced a best observed objective about 0.1580319. The [formal rejection](../../../lean/statements/incidence.md#pricing-the-entire-cone) instead uses the polar identity and a purported all-field guarantee. | Wrong searches invalidate the reported numerical rivals. They supply no global bound. The formal rejection survives. Recheck any numerical enclosure separately. |

The phrase “reproduce the exact optimizations” in the walkthrough can sound like running verified code. The surrounding proof links help. At the next relevant edit label the commands independent Python checks and the interaction a tested illustration. Distinguish these from [runEuclid](../../../lean/CRT/Examples/Execution/EventExecutionExamples.lean#L84-L106), where `euclid_correct` proves the reported natural gcd for every event observer and `euclid_halted` addresses termination of that run. Neither is a benchmark guarantee.

**Priority for assurance.** Reuse ReplaySearch for small exact problems. If larger external searches become routine, check their lower certificates in Lean as well as the returned plan. The [remaining-work inequality](../../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean#L40-L86) suggests a finite checker for Bellman inequalities with explicit coverage of legal states, moves and terminal values. A feasible upper witness plus a matching lower certificate would justify optimality. For repeated numerical design claims prefer checking rational interval endpoints and signs over porting search. There is no corresponding gap in the six-sign decision proof. [Generated implementations](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8225996860) would require a separate workload, translation and accuracy argument.

## Priorities for a researcher decision

| Rank | Candidate and intended reader | Likely benefit | Effort and risk |
|---|---|---|---|
| 1 | Add the three questions above to the current [question index](../../../lean/statements/README.md) and an observation route in [architecture](../../../ARCHITECTURE.md). | Directs buyers, solver users and storage researchers to the right theorem. Zero change in import counts. | Small. Test plain-language searches and check the models on each linked page. |
| 2 | Extract replay bounds for general networks. | Two actual proof clients plus the external test. 14 → 12 for bounds. | Small to medium. Preserve the old frontier, names, attributes and public imports. |
| 3 | Offer a rational cycle solver entry for exact data. | Largest tested reduction, 80 → 12. No existing downstream body user. | Small technical change. First confirm demand, then test a nonsymmetric input and the old spike. |
| 4 | Expose the scalar chart alongside the abstract extension interface when a second user appears. | 155 → 78, but almost all upstream modules remain. | Medium. Avoid creating another hard-to-find module for one use. |
| Defer | Moving the affine iteration, deleting graph compatibility or breaking up the orbit application. | Little demonstrated benefit or loss of the model. | Broad renames would incur migration costs for unmeasured gain. |

Use the existing statement pages as the maintained join between questions, qualified names and module paths. For example add “Which sensor can I afford?” with aliases “expected reads” and “worst path” to the question index. Route to the existing two readers. In the generated reference, the declaration record already associates a name with an owning module. Offer a copyable import and a question link on that record. Generate the association from existing source links and inventory, flag missing or ambiguous owners during review, and leave hypotheses with the theorem. Ownership is a default suggestion. An integrator may deliberately recommend a different public entry or need extra syntax imports. Recheck with a clean client. No second manually maintained theorem table is needed.

### A bounded first migration

1. In a later approved branch create `lean/CRT/Execution/Observers/ReplayBounds.lean` over Recompute. Move only `first_use` and `volume` in the existing namespace with public visibility and explanations. Keep the star family in ReplayFrontier initially. It can move later if users want an independent family example.
2. In [ReplayFrontier](../../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean) replace that block with a public import of ReplayBounds in the header. Keep its two previous public imports, the concrete remaining-work certificate and `frontier`. Avoid duplicating declarations. Add the new owner to the aggregate following the current convention. Retain the old module and root paths. The old closure can grow by one.
3. Check the two proof clients that now receive the bounds through NestedSquare. [Incidence.NestedSquare.optimum_shared](../../../lean/CRT/Examples/Representations/Unfolding/TowerReplay.lean#L225-L232) uses volume for two final outputs. [Incidence.NestedSquare.middle_frontier](../../../lean/CRT/Examples/Representations/Unfolding/SharedLeaves.lean#L136-L142) uses first use of vertex 1 with parents 2 and 3. Keep the latter's `Feasible` dependency on ReplaySearch explicit when narrowing imports. A new bounds-only entry does not by itself shrink either consumer.
4. Rebuild both clients, the old star and six-vertex control, and the new bounds-only import in an external client. Compare the old pinned client before and after changing only its dependency revision. Check the new entry alone cannot see ReplayChecks. Regenerate the full reference, repair current source ranges and statement links, and preserve previous URLs by forwarding moved declaration fragments or retaining a documented compatibility route. Test actual fragment navigation. Keep historical pins fixed.
5. Require the new tracked module in both the root closure and audit. Compare declaration names and hypotheses, the permitted axiom set, discovery controls, source links and required workflows at the reviewed revision. Roll back the small extraction and related routing commit together on a missing theorem, broken old import or lost coverage. Recheck the old client on the restored tree. No compatibility deadline is assumed.

## Reproduction

The audit itself is unverified tooling. These commands assume Bash, Git, Python 3 and the pinned Lean 4.36.0 environment. Keep this directory from the report branch. Run from the repository root with full Git history and a prepared producer whose Lean tree matches the baseline. Use a new private temporary directory with space for the output. The scripts do not change library sources.

### Static graph, compiled cross-check and controls

```bash
D="$PWD/docs/research/library-audit"
B=118c567d042ad4af767c1e6f90014f50e055ff65
out=$(mktemp -d)
python3 -B "$D/test_audit.py"
python3 "$D/audit.py" --rev 53e9a64f00c40096d0f04be8ac212c58772f76df --json "$out/old.json"
python3 "$D/audit.py" --rev "$B" --json "$out/static.json"
cp "$D/Metadata.lean.in" "$out/Metadata.lean"
export CRT_ROWS="$out/metadata.tsv"
scripts/lean-dev exec lake env lean -DwarningAsError=true "$out/Metadata.lean"
python3 "$D/audit.py" --rev "$B" --metadata "$CRT_ROWS" --json "$out/modules.json" \
  CRT.Examples.Representations.Unfolding.ReplayFrontier \
  CRT.Algebraic.Observation.TiltDecision CRT.SAT.Bounded.Cost
```

[The diagnostic](audit.py) reads a commit with Git archive and compares the names against Git's tracked tree. No uncommitted source is inspected. Each JSON entry includes explicit imports as pairs of name and flags (public, meta, all), distinct direct CRT names, direct clients, inclusive closure, public closure, inclusive reverse users, external source targets and outgoing edges across directory roles. With metadata it adds counts by upstream root and CRT references grouped by owner. Subtract the owner and CRT from reverse lists for body-only fan-out. For a name stable across revisions use the full module key and the top-level revision, never the file stem alone.

```bash
python3 - "$out/modules.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))["modules"]
for m, r in d.items():
    if m == "CRT":
        continue
    print(m, len(r["closure"]), len(r["public"]), len(r["users"])-2,
          r.get("upstream"), r["crossings"])
PY
```

[Metadata](Metadata.lean.in) extracts direct imports from Lean's loaded headers including implicit Init, which is removed only for comparison to the explicit source list. Source parsing supports the simple line-oriented headers at this revision. It handles nested comments and the observed modifiers. It is not a general Lean parser. [Controls](test_audit.py) exercise a diamond, an alternate public path, multiple phases, malformed syntax, cycles, missing and unreachable modules, flipped flags, truncated data and stale or incomplete inventories. Header comparison is stronger than testing the parser against its own output. Still verify the producer revision and pins separately. A stale proof with identical imports could pass the header check.

In metadata, M marks modules, I imports, D constants with owners and privacy, and R cross-module CRT references (owner, declaration, referenced owner, constant). Counting module constant arrays gave 31,541 records and 31,438 distinct names, including repeated generated equations. Counting the environment by the audit's ownership rule gave 31,434. The latter is the comparison used here. References use Lean's `getUsedConstantsAsSet` on elaborated declarations, including proof bodies when available. They include elaborator auxiliaries. A missing edge cannot justify deleting an import needed for elaboration, attributes, automation or compatibility. The counts measure neither minimum imports nor proof equivalence. Name and text matches guided inspection only.

For an existing full build set `I` to its `doc/inventory.json` and run `python3 "$D/audit.py" --rev "$B" --inventory "$I"`. The tool requires the actual revision. Here I used revision `387052249004f4d9350762480272590519083b43` for that command, then checked `git diff --exit-code 3870522 "$B" -- lean` and compared the module names. The [earlier verification](https://github.com/barriecooper/computational-representation-theory/issues/475#issuecomment-8223543533) records that build. I reused those compiled artifacts and the existing upstream packages as inputs. In private scratch at the baseline I ran `lean -DwarningAsError=true Audit.lean` and the metadata reader with the package and CRT library directories on LEAN_PATH. The metadata reader took 19.76 s and the audit 14.75 s. These are warm elaborations. The aggregate import is intentional only in the inventory and audit, never in a consumer.

### Standalone consumer

Copy the [client Lake file](client/lakefile.toml) and the baseline toolchain to an empty directory. The following ordinary connected recipe can download dependencies and build missing artifacts.

```bash
git show "$B:lean/lean-toolchain" > "$out/lean-toolchain"
cp "$D/client/lakefile.toml" "$out"
(
  cd "$out"
  unset LEAN_PATH LEAN_SRC_PATH
  lake update
  lake build CRT.Examples.Representations.Unfolding.ReplayFrontier \
    CRT.Algebraic.Observation.TiltDecision CRT.SAT.Bounded.Cost \
    CRT.Examples.Complexity.ErrorIteration
  bash "$D/client/check.sh"
)
```

The run here used the equivalent pinned **warm** client. I seeded a separate Lake project from a local Git copy at the exact SHA with the original remote, inherited packages from the producer manifest and existing compatible library directories. Network protocols were disabled for the client checks. [The runner](client/check.sh) compares the checked-out producer, toolchain and all manifest revisions, clears ambient Lean paths, copies the templates to a fresh checks directory and invokes `lake env lean -DwarningAsError=true` separately. Use a fresh client for each run. The ordinary online bootstrap above was not repeated. [#474](https://github.com/barriecooper/computational-representation-theory/issues/474#issuecomment-8216137401) is historical setup evidence only. Nothing here compares workflow caches or startup performance.

### Scratch cuts and independent runs

To repeat the cuts at the baseline, work outside the library with its compiled modules on LEAN_PATH. For each trial start a fresh file with `module`, the single public import indicated below and `@[expose] public section`. Use `lean -DwarningAsError=true`, adding `-o Trial.olean` and `-o Star.olean` for the first two. Include the scratch directory on LEAN_PATH. These are isolated sufficiency tests, without a full migration or any claim of minimality.

| File | Public import | Source copied from the pinned Lean tree |
|---|---|---|
| Trial | CRT.Execution.Observers.Recompute | ReplayFrontier lines 90–130 and 176 |
| Star | Trial | ReplayFrontier lines 90 and 132–176. Replace only the import in Replay.lean.in with `import Star` and elaborate the resulting client. |
| Rational | CRT.Algebraic.Affine.CycleCorrection | CycleComparison from `def solveRational` through the proof ending in `abel`, inside namespace Incidence.AffineGraph.Cycle |
| Chart | CRT.Algebraic.Deformation.SharedCorrection | OrbitCorrection lines 14–26, then close namespace Incidence.Extension. Use this block in place of the public section header because it already contains one. |

I also ran the following checks at the unchanged mathematical sources with Python 3.12.14, SymPy 1.14.0, NumPy 2.3.5, SciPy 1.17.0 and Node 24.22.3. Assertions were enabled. Exact arithmetic does not certify the programs.

```bash
python3 -B docs/mathematics/incidence/sensor-check.py
python3 -B docs/mathematics/incidence/stopping-check.py
node docs/mathematics/incidence/integer-step.js
python3 -B docs/mathematics/incidence/guard-check.py --search
```

The [path check](../../mathematics/incidence/sensor-check.py) covers widths 1, 2, 5 and 6. The [expected check](../../mathematics/incidence/stopping-check.py) compares fixed and mixed frontiers for six signs at odds 1/3, 7/17, 5/11 and 1. The integer design command runs its default controls. The [numerical rival search](../../mathematics/incidence/guard-check.py#L99-L126) used the five listed starts, scale in [0.1, 10], multiplier in [0, 2], Nelder–Mead position tolerance 1e−10 and iteration cap 5,000. Its separate scalar witness search used bounds (0, 8) and tolerance 1e−13. These are search settings, not certified error bounds. No conclusion here depends on assuming a globally optimal numerical search.
