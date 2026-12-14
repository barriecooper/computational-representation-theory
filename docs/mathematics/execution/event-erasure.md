# Certified observer-directed event erasure

[Topic overview](README.md)

If an observer reads only a tag, can the runner avoid building a large snapshot? The proof connects the data an observer needs to the fields a program actually produces.

## Interface and theorem map

A `Program` has one mathematical `next`, one endpoint-derived tag in `Fin n` and two pure producers. The type of each field can depend on the tag. Both producers take the tag and transition endpoints, and neither takes the other producer's result. Each kind has an occurrence bit and two field bits. Without the occurrence bit, the event is absent and its field bits have no effect. An occurrence with both field bits off produces a tag-only packet. This lets a counter distinguish a retained occurrence from an identity update. A retained field is available at its declared type.

The support is finite, static and conservative. `Factors` states the condition for a pre-existing full observer to agree, at every state and packet, with a supplied update through projection, including identity for omitted occurrences. New observers can take the projected interface directly. Dependency inference for arbitrary Lean functions and dynamic minimal supports are outside this construction.

| Declaration | Checked statement |
| --- | --- |
| `Support.includesBool_correct`, `union_left`, `union_right`, `union_least` | Executable inclusion agrees with semantic inclusion. Union is a least upper bound, ignoring field bits of omitted kinds. |
| `Packet.project_restrict`, `Packet.project_of_includes`, `Program.emit_restrict` | Composing optional projections is intersection of requirements. Projecting a larger packet to included support recovers the smaller packet. |
| `Program.specialise`, `run_correct`, `compile_correct`, `compile_factorised` | Derive the smaller emitter and prove equality with full-then-project or an observer that supplies the factorisation witness. The fuel and incoming state are arbitrary. |
| `Program.run_state`, `run_empty`, `run_full` | The mathematical result is independent of support or observer. Empty support leaves the observer state intact. Full support recovers the canonical fully instrumented run. |
| `Program.run_project`, `runProduct_correct` | Each component of the shared product sees its own projection. The product result agrees with separate executions. |
| `Program.emitCosted_eq`, `runCosted_result`, `runCosted_charge` | The costed emitter returns the executable packet and the branch tariff. The interpreter recovers the ordinary observed result and the corresponding accumulation of charges. |
| `Program.compileCosted_eq`, `productCosted_eq` | The costed compiled runs return the executable single or product result paired with its compiled-path cost. |
| `Program.compiled_zero_instrumentation`, `compiledProduct_zero_instrumentation` | Empty support and empty union both incur zero selection, producer, observer and packet charges during execution. The nonempty paths reduce to the existing specialised and product profiles. The erased interpreter visits the successor once per iteration, and `runErasedCosted_eq` recovers the erased result and core-only charge. |
| `Program.specialised_payload_mono`, `product_payload_le`, `product_cost_bound` | Inclusion is monotone for producer work. A product pays at most the sum of the two producer bills and at most 14 extra units per retained shared packet for component projections and updates. |

The full emitter asks for both fields of the same packet constructor that the specialiser uses. The specialiser checks whether to emit before it reaches the two producer branches. It passes the result to the existing online runner. The pointwise projection equation and runner equality preserve order and multiplicity, including with a trace observer. The empty-support compiler path calls `runErased`, which skips tag selection as well as producers. The product emits the union packet once. Both observers read that packet through projections, and any shared producer runs at most once per occurrence. No trace is needed unless requested by an observer.

## Cost model

`emitCosted` pairs each selected producer's result with its weight in that field's branch. It returns immediately for an omitted event. `runCosted` consumes the optional packet and applies the observer only when a packet exists. The result and charge theorems connect these operations to the executable emitter and runner on every initial state and fuel. They also show that the earlier `executionCost` recurrence is the cost projection of the interpreter when the per-packet update surcharge depends only on the packet. The recurrence counts one next-interface test per call and one mathematical transition per success. Fuel zero makes no call, and an early halt adds one test. This runner uses no endpoint probe.

The nonempty specialised path charges for the tag call, one indexed mask lookup, the occurrence test and optional observer dispatch. It charges two further field tests when the occurrence is retained. A retained packet contributes one packet construction and one observer invocation. Each executed producer contributes its supplied nonnegative endpoint-dependent weight. The omitted-kind and omitted-field equations give zero producer charge for the suppressed computation. The compiled empty path pays only for the mathematical branches. In a product, the shared packet incurs one charged wrapper invocation, separate from each retained component's observer invocation. Per retained shared packet, each component can add at most seven units covering mask lookup, occurrence and optional dispatch tests, and, if retained, two field tests, a projected packet and a component observer invocation. An empty union skips the wrapper and both components during execution.

The tariffs are source-level hypotheses. Producer weights describe the work assigned to each producer, and the model charges a unit for transition, test and update calls without a bound on the bodies of those calls. The tag and lookup tariffs also assume bounded work. Reference counting, product tuples, native bytes and peak memory require separate models. Packet counts sum constructions over the execution.

Setup is outside these execution profiles. A single runner scans at most `n` support entries and fills an `n`-entry table only on the nonempty path. A product first fills both component tables. Its union scan makes at most `n` union evaluations, and a nonempty union table adds another `n`. Each union evaluation uses two indexed component lookups and constant Boolean work. These counts use the finite source-level construction model. The cost of evaluating either caller-provided support function must be supplied separately. The lower-level `run` uses the supplied lookup directly.

In the countdown example, both paths count the same occurrences from the same incoming state. `compiled_occurrence_profile` identifies the costed compiled result with full construction followed by the occurrence projection. Under the assigned scalar weight 1 and snapshot weight `width`, its total is exactly `10 * n`. `full_profile` gives `n * (width + 6)` for the full constructor and one dispatch on each of the same `n` successful steps. This is a lower tariff for full-then-project: the latter calls that constructor on every step, pays for the projected wrapper invocation, and adds nonnegative projection and downstream observer work. Thus for positive `n` and `width > 4` even the lower tariff exceeds the compiled cost, and taking `width = n` gives a quadratic baseline tariff and a linear compiled tariff. Both execute the same sequence of mathematical transitions and tests.

## Evidence and extraction boundary

The checked controls include zero fuel, initial and late halting, fresh and nonzero incoming states, occurrence-only and empty support, both fields, selective omission, chronological replay and a product with overlapping scalar support. The canonical example has two alternating kinds and distinct scalar and list payload types. The benchmark checks matched results before timing the five paths.

The comparison is an instance of observable equivalence in [Issue #1](https://github.com/barriecooper/computational-representation-theory/issues/1). It preserves a chosen readout and exhibits different work in its quantitative representation. It supplies no lower bound on alternative representations of the countdown. Candidate certificate boundaries are the projection-composition law, operational simulation, and cost recurrences plus the two profile equations. The generic dependency chain starts at `EventObserver` and has no Mathlib, SAT or incidence-graph dependency. Public extraction still needs the prior provenance, rights and attribution review. Same-pin imports and independently replayable certificates are separate targets. The later bounded TM0 pilot instantiates the compiler on machine transitions. The external compatibility, trust and transport gate precedes tableau or uniform generator work. [Machine pilot](bounded-tm0.md) · [Current roadmap](../../../ROADMAP.md#formalisation-priorities)

## Native comparison

The [raw CSV](event-erasure-benchmark.csv) records ten measured trials per variant after two warmups. The five paths occupy each starting position twice per case. Times below are median and min–max in microseconds. Compilation of the finite support is included in the timings for each call. Cases are bounded to 20,000 steps and width 512. The runner compares full-then-project with selective execution and the union product with separate specialised runs, and checks the erased mathematical result.

| Steps | Width | Full then project | Selective | Shared product | Separate | Erased |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 512 | 3312.9 (2212.8–4986.2) | 38.1 (36.9–210.8) | 71.3 (66.0–409.5) | 84.2 (79.9–438.0) | 6.4 (6.2–6.8) |
| 2000 | 0 | 228.5 (212.5–725.7) | 159.5 (136.8–360.3) | 303.9 (245.6–548.3) | 350.1 (300.5–862.8) | 24.4 (22.8–92.4) |
| 2000 | 32 | 880.0 (745.4–1376.7) | 207.3 (136.8–1233.5) | 273.2 (253.5–2322.7) | 344.1 (300.8–1683.7) | 23.1 (22.6–25.5) |
| 2000 | 256 | 5427.1 (4425.4–9292.9) | 152.1 (134.4–378.8) | 277.2 (260.1–462.2) | 385.5 (305.7–1471.7) | 24.2 (22.4–173.5) |
| 20000 | 0 | 2643.0 (2262.7–3152.0) | 1607.5 (1429.5–1825.2) | 2777.9 (2664.3–3441.1) | 3721.4 (3461.3–5555.8) | 274.5 (222.9–386.4) |
| 20000 | 32 | 9189.5 (8029.8–30828.9) | 1540.5 (1439.7–2022.0) | 3130.6 (2775.4–3507.7) | 3749.2 (3373.5–7349.2) | 245.6 (221.9–477.5) |
| 20000 | 256 | 51306.3 (48740.2–107141.8) | 1557.0 (1466.0–2339.5) | 2944.2 (2687.9–3828.7) | 4001.9 (3303.9–8622.4) | 227.8 (221.7–483.8) |

At width zero the median selective advantage is about 1.4–1.6×. Skipping snapshots raises that advantage to about 33× at 20,000 steps and width 256. The union product shares a cheap scalar and beats the separate runs at each median by about 1.2–1.4×, with overlapping trial ranges. The comparison combines scalar sharing with a single traversal of the mathematical steps and cannot isolate either contribution. An earlier native path that rebuilt its support table at each lookup could lose to full-then-project at width zero and to separate product runs. The producer bound holds in the declared model independently of these timings.

At the recorded benchmark revision, the generated `Incidence/EventErasure.c` places both producer calls after the occurrence branch, each under its own flag in `Program_emit`. The full emitter calls both producers unconditionally. `EventErasureExamples.c` routes the second producer to the separately compiled `snapshot` entry point. The erased branch of `Program_compile` invokes `runErased` with only the successor. The final generated C calls `Array.ofFn` before starting the specialised runner and captures the resulting table in the lookup closure. An earlier function-returning table helper rebuilt the array at lookup time after arity lowering. Passing the materialised vector explicitly fixed that path. `EventErasureBenchmark.c` puts the measured call between the two monotonic clock reads. The branch inspection is for the generated C on this build.

The run used Lean 4.36.0 on Linux 6.18.64 x86-64, Intel Xeon Platinum 8573C, a two-CPU cgroup quota and an 8 GiB memory limit. Timing variability remains visible, particularly for short erased runs.

### Matched occurrence-counter control

The focused `--occurrence-counter` run uses the same count and incoming state for both paths, with width equal to the number of steps. Both variants returned `steps + 7` and the final mathematical state 0. After two warmups, six measured trials per variant alternated which ran first. Native medians for full-then-project and compiled occurrence-only were 146.6 and 10.6 µs at 128 steps, 1,865.8 and 39.3 µs at 512 steps, and 7,724.4 and 86.4 µs at 1,024 steps. These measurements supplement the source-level theorem. [Raw occurrence-counter trials](event-erasure-occurrence-control.csv)

## Verification

With the pinned Lean toolchain on PATH, run from `lean/`.

```sh
lake build CRT.Examples.Execution.EventErasureExamples eventerasebench
.lake/build/bin/eventerasebench > ../docs/mathematics/execution/event-erasure-benchmark.csv
.lake/build/bin/eventerasebench --occurrence-counter > ../docs/mathematics/execution/event-erasure-occurrence-control.csv
lake build
lake env lean Audit.lean
lake env lean SATBenchmark.lean
```

The original focused and native build took 5.0 s, the native run 1.5 s, the warm full build 7.1 s and the separate transitive audit 4.0 s. The original audit checked 4,910 declarations. The toolchain and dependency pins match the base. Early proofs needed explicit transport across the dependent observer state and a branch-local bound for product cost. Initial benchmark elaboration exposed a name clash and a missing instance for variant indexing, both corrected before the recorded run. Development time per milestone was unmeasured.

The cost-linkage revision requested in the [PR review](https://github.com/barriecooper/computational-representation-theory/pull/124#pullrequestreview-6170746019) adds the operational evaluator, compiled dispatch laws, and matched counter control. The recorded counter run took 0.09 s. After adding the single-pass erased evaluator, focused and native builds passed in 4.5 s and both benchmark commands passed their result checks again. The warm full build passed in 9.5 s and the separate audit checked 4,955 declarations in 4.2 s. The SAT benchmark elaboration, pin comparison and diff check also passed. Generated benchmark C places both counter calls between clock reads. The costed interpreter is a Lean source-level model.

[Issue #123](https://github.com/barriecooper/computational-representation-theory/issues/123) commissions this work on merge commit `2faab16b20b5a62de5b1bddb69dc8047c8a6893a`. The staged transition, optional projection, runner and product laws are reused from [Issue #121](event-observer-laws.md). The support interface, generated emitters, cost model and countdown experiment are new.
