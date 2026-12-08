# Certified event observers and execution

[Topic overview](README.md)

[Issue #121](https://github.com/barriecooper/computational-representation-theory/issues/121)
commissions this work on baseline `32a8fe5ac35b6a300a79d4ddf094fc6bf48bde45`.

## Imports and laws

| Import | Checked interface |
| --- | --- |
| `Incidence.Execution.Observers.EventObserver` | `Hom` preserves the initial state and commutes with each update. `Hom.fold` transports folds from arbitrary states. `fromTrace_unique` identifies the unique interpretation of the reverse trace, and `toNoOp_unique` the unique map into the unit observer. `fold_append`, `fold_product`, `fold_project` and `project_comp_update` handle sequencing, pairing and optional event projection. |
| `Incidence.Execution.Observers.EventExecution` | `runObserved_correct` relates the online and plain runs. `runObserved_transport`, `runObserved_product` and `observation_eq_trace_fold` apply to the actual runner. `runObserved_add` and `runClassified_add` compose fuel segments. `transitionCount_eq_length`, `trace_length_bound` and `trace_short_implies_halted` certify transition accounting. |
| `Incidence.Execution.Observers.EventScan` | `scanWith_simulate` and `filterWith_simulate` transfer result equality and an arbitrary state relation through structural recursion. The scan entry for unlike inputs supports corresponding short-circuit stages. |
| `Incidence.Execution.Observers.EventResources` | `weighted_fold` gives the additive profile and `weighted_prefix_le` its monotonicity. `LiveUsage.valid_prefix`, `release_succeeds_iff`, `peak_bounds_prefix` and `peak_attained` give checked live usage and exact peak semantics with an inherited peak. |
| `Incidence.Execution.Observers.EventStaging` | `Projection.correct_run` preserves the full result pair from any incoming state. `runErased_correct` relates complete erasure to every observer's mathematical result. |
| `Incidence.Examples.Execution.EventExecutionExamples` | Euclid evaluates to the GCD and halts with fuel `b + 1`. Checked controls cover zero fuel, a nonhalting transition system and an exact-boundary halt. |
| `Incidence.BoundedSATObserverLaws` | `tableWith_simulate` instantiates structural simulation on the actual SAT kernel. `tableWith_transport`, `tableWith_product`, `tableWith_replay` and `Tree.runWithObserver_project` derive transport, fusion and ordered replay. |

Chronological replay reverses the reverse accumulator once. Every successful transition consumes one unit of fuel and emits exactly one event. At the endpoint, `runClassified` calls the step function once more to distinguish a halt from exhaustion, even at zero fuel. That call can repeat a halt test already performed by the runner and can construct an unused event payload if the system can continue. It sends no observation and consumes no transition fuel. The segmented status law is an equality of results and permits different numbers of probes. Machine costs will need separate statements about transition computation and observation payloads.

The checked allocation observer uses one caller-chosen unit. Releases require sufficient balance and failure is absorbing across segments by `fold_append`. The overlap control has joint peak 7 and individual peaks 5 and 6. This models abstract live usage. The SAT storage bounds continue to use the accepted storage pass.

SAT preserves ordered rows, the short-circuit sequence, the public entry points and the six certified counts. The tree proof uses the child row equalities to align the parent candidate checks. The same state relation passes through candidate, clause, pair and bit updates.

## Source provenance

The graph-derived interface, reverse trace and optional projection were already in the baseline. Their exact graph source blobs and original port are recorded in the [Issue #119 observer notes](certified-event-observers.md#source-and-compatibility).

The implementation uses the source snapshot specified in the commission. Both revisions were inspected. The selected snapshot already includes Lean module headers. The historical merge provides a comparison of blob identity.

| Seminar file | Used at `534db0c3f27ef9808595a823b8d5c40a73615bc7` | At `24e8bccf3cb2ee641bb74d3a2bb474e65c4d6407` |
| --- | --- | --- |
| `Workshop/Instrumentation/Basic.lean` | `fdea688ba43bf8f23d8772205f0b7f0a398721ad` | `ec1223369dac092d4fee0b1a59bf98a1e8afe207` |
| `Workshop/Instrumentation/Proofs.lean` | `57a1d927aa52aa7cbe252c197755af1bf42f78d9` | `56dd11ad1e21570a9016a573a0df96ae3a5c80ca` |
| `Workshop/Algorithms/Euclid.lean` | `8e4b0738403e61d82f174658b50313779b75dfea` | `48faa4af4f8706092d3fea7e2344cbf00351b8a0` |

The seminar's [PR #10](https://github.com/barriecooper/LeanAIseminar/pull/10) introduced the runners. [PR #12](https://github.com/barriecooper/LeanAIseminar/pull/12) added replay and Euclid proofs. The port retains `AlgorithmStep`, its event constructor, both runner equations, and the independence and GCD proofs. It replaces the duplicated observer definitions with the baseline interface and generalizes the trace-fold proof through relational simulation. The morphism, segmentation, status, exact count, structural simulation, SAT lifting, resource and staging proofs are new. The researcher confirmed authorship of the reused observer theory. Any public release still needs a rights and attribution review for the exact graph and seminar material.

## Staged instrumentation

A `StagedStep` shares the mathematical successor function between all variants. The full event is a separate, pure and total function of the endpoints. A projection witness supplies a smaller emitter and a checked equation for each reachable transition. The reduced path calls only that emitter. Complete erasure calls only the mathematical successor function and constructs no observed result pair. The proof covers deterministic fuelled transitions. The benchmark witness keeps even tags and skips construction of a 24-item snapshot. The selective path retains an optional tag and its observation state.

Identity, empty and nested projections have witness constructors. Composition can reuse the first smaller emitter. Computing a minimal union of payload capabilities for product observers and deriving smaller emitters from a richer typed payload representation remain follow-up work. A bounded continuation would give each tag a typed payload family, make snapshots lazy at the designated emission boundary, and derive witnesses and product projections from explicit static support. Checking the output pair and auditing the native path would extend the current example. Effectful instrumentation and arbitrary Lean source transformation fall outside this fragment.

## Candidate extraction boundary

The generic modules above have no graph, SAT or Mathlib imports. They can be consumed independently of the CRT root import. Keep SAT as a separate integration example and keep Euclid and the allocation traces as runnable controls. A fresh pinned consumer could import checked `EventObserver`, `EventExecution` and `EventScan` providers and prove a residual execution law for its own step or scan. Compare ordinary same-pin module imports with independently replayed certificates for selected providers and measure residual build and dependency closure sizes. Neither certificate replay nor downstream installation is evidenced by this commission.

For the next machine commission, first specify deterministic configurations and an event vocabulary, then certify tableau adjacency and the relationship between fuel and acceptance. Effective uniformity needs an explicit generator and a bound on its computation. The generic laws apply before those model-specific arguments.

A fresh core-only consumer can check a residual theorem after the providers have
been compiled. This example was checked against the standalone provider oleans.

```lean
import Incidence.Execution.Observers.EventExecution
import Incidence.Execution.Observers.EventResources

open Incidence.Instrumentation

def next (x : Nat) : AlgorithmStep Nat Nat := .event (x + 1) x

theorem tally_replays (fuel x carry : Nat) :
    (runObserved next (weighted id) fuel x carry).2 =
      carry + (runObserved next (EventObserver.trace Nat) fuel x []).2.reverse.sum := by
  rw [observation_eq_trace_fold, weighted_fold, List.map_id]
```

## Verification and native measurement

Run from `lean/` with the pinned Lean 4.36.0 on PATH.

```sh
lake build Incidence.Execution.Observers.EventStaging Incidence.Examples.Execution.EventExecutionExamples Incidence.Execution.Observers.EventResources Incidence.BoundedSATObserverLaws
lake build
lake env lean Audit.lean
lake env lean SATBenchmark.lean
lake build satbench
.lake/build/bin/satbench --observer-comparison > ../docs/mathematics/execution/event-observer-benchmark.csv
```

The focused and full builds took 4.4 s and 11.2 s on the warm module cache.
The separate audit took 5.4 s and checked 4,677 declarations under the
existing transitive axiom policy. Standalone builds of the six generic and
example modules used only Lean's bundled libraries and a temporary
`LEAN_PATH`. The dependency and toolchain pins matched the baseline.

The native run used Linux 6.18.64 on x86-64 AMD EPYC 9V74, a two-CPU cgroup
quota, an 8 GiB memory limit, Lean 4.36.0 release and its bundled LLVM clang
23.1.1. Each pair had two warmups and eight recorded monotonic-clock trials.
The two variants ran first on four recorded trials each. The workload was
bounded to the existing 19 SAT cases, a 100,000-step counter and a 10,000-step
staged iteration with at most 24 snapshot entries per event. The native
dependency compilation initially ended at link time because the benchmark
import list changed during that build. A sequential retry with the cached
dependencies built and linked in 5.2 s. The comparison execution took 1.7 s.
The first native attempt took 4m28s. Development time by proof milestone
was unmeasured.

Across the 19 SAT cases, the median of the per-case median ratios was 2.34
for no-op versus legacy decision (case range 1.78–3.60) and 1.03 for
count-plus-trace versus count alone (case range 0.98–1.26). Times below are
medians with minimum–maximum in milliseconds.
[Raw trials](event-observer-benchmark.csv)

| Case | First path | Second path |
| --- | --- | --- |
| SAT width 9, decision | Legacy 8.51 (7.96–9.59) | No-op 28.57 (26.76–32.02) |
| SAT width 9, counts | Count 30.42 (28.34–33.77) | Product trace 35.88 (32.85–53.66) |
| 100,000-step iteration | Plain 1.99 (1.68–4.26) | No-op 2.35 (2.17–2.53) |
| 100,000-step iteration | Count 2.61 (2.39–6.11) | Product trace 3.00 (2.94–5.11) |
| Staged iteration, projection | After construction 2.93 (2.74–3.13) | Selective 0.45 (0.42–0.78) |
| Staged iteration, erasure | Rich no-op 2.60 (2.52–3.51) | Erased 0.10 (0.10–0.12) |

SAT decision timings include the entire table traversal. Count-plus-trace
includes construction and retention of the reverse trace. Checks and
chronological readout take place outside the timed closures. The legacy
transition runner still calls the event-producing step. The staged example
separates payload construction from state threading, although each pair
measures the entire path. Generated `.lake/build/ir/SATBenchmark.c` connects
the full path to `StagedStep_step`, the selective path to
`StagedStep_Projection_step` with the reduced emitter, and the erased path
to `StagedStep_runErased` with just the successor closure. The full emitter
calls `List.range` and maps the snapshot values. The reduced emitter
computes parity and the optional tag. These measurements give no native
byte or general speed claim.
