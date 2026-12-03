# Event observers for certified execution

[Topic overview](README.md)

Issue #119 pilots observer-based execution on the accepted bounded-interface SAT
decomposition. The baseline is `1b1c1575e16046ce78baf296bd15a9eb1d0a81f6`.
[Commission and supplementary source assessment](https://github.com/barriecooper/computational-representation-theory/issues/119#issuecomment-7374661943)

## Source and compatibility

- The graph repository at commit `5a758b721293a5e06d6b242b8392d7f8c77e187c`
  supplies the three-field `EventObserver` structure and identity update for
  the no-op observer in `Basic.lean` (blob
  `e97abaf6aebd4f077bbbd61fc8ad0c73d33bbf3b`). `SearchTrace.lean` (blob
  `b803face61e2a4c38c3b6612c85cf0cb20c9c5d7`) supplies the optional
  rich-to-coarse lifting pattern and reverse-list recording. The port factors
  those patterns over arbitrary vocabularies. Graph events, resource profiles and
  search instrumentation remain graph-specific. BFS relates visited sets and
  queues, DFS relates its own search state, and the public
  `run_visited_independent` results concern visited sets. Their traversal
  proofs quantify over observers and use graph-specific transitions.
  [Pinned graph source](https://github.com/barriecooper/graph-algorithms-complexity/tree/5a758b721293a5e06d6b242b8392d7f8c77e187c/GraphAlgorithmsComplexity)
- The seminar repository at commit `43953c8cbe20d6d17a3c9abb863bd9bbb4ef8b80`
  has the same observer structure. `Workshop/Instrumentation/Basic.lean`
  (blob `fdea688ba43bf8f23d8772205f0b7f0a398721ad`) defines
  `AlgorithmStep S E := Option (S × E)` and provides the fuelled runners
  `runObserved` and `runPlain`. `Proofs.lean` (blob
  `57a1d927aa52aa7cbe252c197755af1bf42f78d9`) proves
  `runObserved_correct` and `observerIndependent` for arbitrary observers
  and starting observation states. `observation_eq_trace_fold` starts at
  the observer's initial state. The Euclid example (blob
  `8e4b0738403e61d82f174658b50313779b75dfea`) proves fuel sufficiency and GCD
  preservation separately from runner independence. The actual seminar pin is
  Lean 4.37.0-rc1. All three unchanged files accepted Lean 4.36.0 without
  workshop dependencies using the commands below.
  [Pinned seminar source](https://github.com/barriecooper/LeanAIseminar/tree/43953c8cbe20d6d17a3c9abb863bd9bbb4ef8b80/Workshop)

Neither checkout contained a licence file. The graph instrumentation history
for the ported files lists the researcher who commissioned the reuse. The
seminar instrumentation history also lists Gihan Marasingha. The seminar
runner was checked in a temporary checkout. Confirm permission before
vendoring seminar sources for the machine commission. Keeping the graph port
local avoids a dependency on either teaching repository. The graph colouring
teaching code provides examples of observer threading and concrete controls.
The reusable runner laws come from the seminar instrumentation.

From the pinned seminar checkout, with the target `lean` on PATH:

```sh
export LEAN_PATH=/tmp/issue119-seminar-oleans
mkdir -p "$LEAN_PATH/Workshop/Instrumentation"
lean -o "$LEAN_PATH/Workshop/Instrumentation/Basic.olean" Workshop/Instrumentation/Basic.lean
lean -o "$LEAN_PATH/Workshop/Instrumentation/Proofs.olean" Workshop/Instrumentation/Proofs.lean
lean Workshop/Algorithms/Euclid.lean
```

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
These are concrete controls. General fusion and trace replay for the SAT
runner remain follow-up proof work.

## Reuse in later commissions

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

## Follow-up observer theory

Prove runner fusion and observer morphism laws for updates that commute with
event interpretation, including replay from arbitrary incoming observer state.
For transition systems, specify segmented execution across fuel boundaries
and track halting separately from fuel exhaustion. State resource semantics
with explicit allocation, release and peak usage. Keep IO timing separate
from pure resource observations. A future benchmark can balance the order of
old and new runs to test sensitivity to fixed-order effects.

## Native benchmark

Run from `lean/` with the pinned toolchain on PATH.

```sh
lake build Incidence.BoundedSATObserver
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

After the review revision, warm-cache wall times were 8.151 s for the focused
build, 6.873 s for the full build, 3.262 s for the standalone audit, 4.585 s
for the incremental native build and 2.135 s for the executable run. The audit
covered 4,390 declarations. Earlier in this worktree, the first full build
and the first native build took 91.665 s and 237.074 s respectively.
Development time by milestone was not measured.
