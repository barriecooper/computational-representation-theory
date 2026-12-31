# Event observers for certified execution

[Topic overview](README.md)

Can a solver produce its usual answer and count its work in the same run? An observer updates a separate record as the solver processes a [Boolean satisfiability problem](../boolean-sat/bounded-interface-sat.md). Choosing an observer changes what we learn about the run while preserving the solver result.

## Source and compatibility

[Development of Events and Observers](../../contributing/source-provenance.md#observer-instrumentation) · [Earlier compatibility tests](../../evidence/observer-sources.md#source-and-compatibility)

## SAT kernel and laws

`Tree.decideSAT` runs `Tree.runWithObserver` with the no-op observer.
`Tree.observedCounts` uses the same kernel with the additive interpreter.
`Tree.table` specifies the ordered result. `Tree.countedTable` supplies the
accepted counter specification and continues to provide the storage profile.
`observedCounts` returns the six-field `Counts` record. Use `countedTable`
for retained rows, largest table and the abstract peak retained row bound.

The kernel computes the left and right child tables before testing parent
candidates in row order. Each fork precomputes both bag intersections once
before its candidate filter. Each candidate emits one event before checks start.
A clause emits an event before its first literal, including for an empty
clause. The emptiness check and scan share one literal-list view. Each literal evaluation, join pair and shared-bit comparison emits an
event. Literal scans and join scans stop at their first success. Local clause
scans and bit comparisons stop at their first failure. For a parent candidate,
local checks, the left join and the right join short-circuit in that order.
The count observer distinguishes empty clauses within the clause event. The
kernel carries the observer state without allocating a trace. Tracing is an
opt-in interpretation that reverses once at readout.

`runWithObserver_rows` proves ordered equality with `table` for every
observer. The proof erases observation state through the compositional scans
and filters and then inducts on the decomposition tree. This route avoids
an explicit stack representation and fuel adequacy proof for SAT. The counter
simulation strengthens the induction to arbitrary incoming observer state.
It uses the accepted scan and filter capacity results where a specification
stage contributes zero, and `observedCounts_eq` establishes exact agreement
for each of the six counters. The three transported bounds apply directly to
the new interpreter. Generic product and projection fold laws are in
`EventObserver.lean`. The native control also compares the count/trace
product against separate counts, separate traces and the chronological fold.
The comparison tests these inputs. For general fusion and ordered replay on the SAT kernel, see `tableWith_product` and `tableWith_replay` in the [observer laws](event-observer-laws.md#imports-and-laws).

<a name="reuse-in-later-commissions"></a>
## Where to observe a computation

- **Boolean circuits.** Place events at the ranked evaluation steps. Preserve
  the existing assignment invariants and distinguish dynamic evaluation
  events from the stored gate charges, which count syntax.
- **Turing machines.** A deterministic transition returning a successor and
  event fits the seminar runner. Prove the selected fuel or halting condition
  for each computation, and state separately how events measure machine work.
  The generic trace law concerns emitted events and leaves per-step payload
  cost to the machine model. Both seminar runners call the same event-producing
  transition, so even `runPlain` may pay for rich payloads. Choose a coarse
  vocabulary for ordinary stepping when materialising payloads is expensive.
- **Reciprocal compiler and arithmetic programmes.** A sequential arithmetic
  instruction interpreter could emit arithmetic and inversion-attempt events,
  preserving the order and the failure boundary of `runProduct` and
  `runBatchCode`. Keep exact instruction tallies distinct from allocation
  and bit costs. The symbolic polynomial denotation over complex scalars
  supplies no executable scalar timing model.

<a name="follow-up-observer-theory"></a>
## What the laws measure

The [generic laws](event-observer-laws.md#imports-and-laws) transport updates along observer morphisms, allow replay from an arbitrary incoming state and compose segments of a fuelled execution. Halting and fuel exhaustion are distinct. Allocation, release and peak usage have explicit resource semantics. The native benchmark below measures elapsed time separately. Alternating the order of the old and new runs would test sensitivity to fixed-order effects.

## Native benchmark

Run from `lean/` with the pinned toolchain on PATH.

```sh
lake build CRT.SAT.Bounded.Observers
lake build
lake env lean Audit.lean
lake build satbench
.lake/build/bin/satbench > ../docs/mathematics/boolean-sat/bounded-sat-observer-benchmark.csv
```

The native executable compares legacy table decision, no-op observer decision,
legacy counting with storage accounting, and additive observer counting on
the same supplied decompositions. The timed count pass compares all six
counters on every trial. Phase timings still come from an independent IO pass
with separate local and join filters. These numbers measure that pass.
The native solver timings enclose the computation without phase hooks. The
clock reads occur in IO outside the pure observer.

The run used Linux 6.18.64 on x86-64 AMD EPYC 9V74, with a two-CPU cgroup
quota and an 8 GiB memory limit. Each of the 19 cases ran twice for warmup and
seven times for the recorded trials. Timings use monotonic nanoseconds. Each
trial runs the legacy and shared solver paths in that order, followed by
legacy and shared counting. Differences include the traversal implementation
and its observer calls. The legacy count time also includes the original
storage accounting, so the count ratio compares the two shipped passes.

The [raw CSV](../boolean-sat/bounded-sat-observer-benchmark.csv) records all 133 trials.
Across cases, the median of the per-case median time ratios (shared divided
by legacy) was 2.36 for solver decision and 0.93 for counting. The observed
ranges were 1.67–3.26 and 0.70–1.05 respectively. The smallest cases are close
to the observed 20 ns clock granularity. On `width_large`, the median
decision time increased from 8.67 ms to 28.27 ms, while the median count pass
decreased from 36.24 ms to 30.88 ms. The no-op path still has measurable
overhead. This comparison measures the full traversal and does not isolate
the cost of event dispatch. All answers, six operation counters and three
storage fields matched the archived Issue #117 CSV row for row.
