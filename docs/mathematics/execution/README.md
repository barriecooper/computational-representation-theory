# Certified observers and bounded machines

The [bounded-interface SAT solver](../boolean-sat/README.md) checks what a supplied valid decomposition lets us compute and count. Certified erasure asks a different question about the same style of instrumented execution: which event data can we skip computing while preserving the result and the requested observation? The countdown below isolates producer cost, and the bounded machine shows how the checked runner fits a legal transition semantics.

## Matched observations and producer cost

In the synthetic countdown, start at $n$ with $n$ steps of fuel and incoming counter $7$. For snapshot width $n$, both paths return mathematical state $0$ and count $n+7$. They follow the same transitions and pass information to the same occurrence counter.

| Path | Data produced on each transition | Source tariff over the run |
| --- | --- | --- |
| Full then project | Construct the scalar and width-$n$ snapshot, then discard both fields for the counter. | At least $n(n+6)$. The checked full emission and dispatch cost excludes additional projection and downstream observer work. |
| Compiled occurrence-only | Retain the occurrence and skip both producers. | Exactly $10n$, including selection and the observer call in the declared tariff. |

The native matched-counter trials include support compilation in the measured calls. At $n=512$, the medians were $1{,}865.8$ and $39.3$ microseconds, respectively. These are measurements of a synthetic payload stress control. The SAT observer uses its own counted join and has no corresponding selective-erasure speedup result. [Checked full tariff and matched run](../../../lean/Incidence/Examples/Execution/EventErasureExamples.lean#L59) · [Native trial data](event-erasure-occurrence-control.csv) · [Measurement setup](event-erasure.md#matched-occurrence-counter-control)

A staged executor has one successor semantics and exposes typed events. A trace can be replayed as an observer fold, products combine observations, and a finite, statically declared support determines which event kinds and fields a compiled runner constructs. The current compiler has two independent typed producers per transition, both taking the kind and endpoints. To reproduce a full observer, its update must factor through the projected packet and act as the identity on omitted occurrences. The checked specialization preserves the result and that observation for any incoming observer state. The source tariff counts selection, payload construction and updates, with zero instrumentation work for empty support. Selection still costs something when producers are cheap. In the countdown example at width zero the selective tariff is ten units per step, versus six for direct full emission and dispatch before any projection overhead. Native measurements of full-then-project and specialization include different work and are reported separately. [Replay](../../../lean/Incidence/Execution/Observers/EventExecution.lean#L114) · [Compiler correctness](../../../lean/Incidence/Execution/Observers/EventErasure.lean#L212) · [Observer factorization](../../../lean/Incidence/Execution/Observers/EventErasure.lean#L226) · [Laws and controls](event-observer-laws.md) · [Erasure cost](event-erasure.md)

## Bounded machine certificate

The bounded adapter for Mathlib’s Post Turing machine (TM0) takes a finite indexed table and pre-coded input. Each successful step writes or moves once. The acceptance theorem relates the result to a legal run within fuel, and the absolute frame theorem preserves initialized cells outside $[-T,\max(0,L-1)+T]$ for horizon $T$ and input length $L$. A final probe classifies the endpoint, including at zero fuel. The costed transition count equals the length of the chronological legal trace and is bounded by fuel under the declared step model. The four-step walk exhausts three steps of fuel and accepts at four. It checks the fuel boundary and tape frame. The width bound supports later tableau work. The [foundation assessment](../../research/machine-foundation-assessment.md) records the reuse gate before such a commission. [Acceptance](../../../lean/Incidence/BoundedTM0.lean#L218) · [Window](../../../lean/Incidence/BoundedTM0.lean#L268) · [Charged step count](../../../lean/Incidence/BoundedTM0.lean#L438) · [Four-step boundary control](../../../lean/Incidence/BoundedTM0Examples.lean#L24) · [Tariffs and boundary cases](bounded-tm0.md)

## Native Post construction and effective uniformity

The native bounded Post library checks construction of a SAT instance from a validated request containing a finite table, word and unary fuel. The checked bound charges declared word/record operations in terms of input bit length. Sequential bit-machine realization, symbolic serialization and scheduling, and further named event/packet correspondence remain paused under Issue #151. [Native Post model](native-post/README.md) · [Construction-cost boundary](native-post/construction-cost.md) · [Lean statements](../../../lean/statements/execution.md#native-bounded-post-construction)

## In this folder

[Generic observer laws](event-observer-laws.md) · [Observer-directed erasure](event-erasure.md) · [Bounded machine controls](bounded-tm0.md) · [Optional Euclid API smoke test](../../../lean/README.md#run-a-small-example) · [Erasure benchmark](event-erasure-benchmark.csv) · [Lean statements](../../../lean/statements/execution.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
