# Certified observers and bounded TM0

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/execution/README.md)

## Certified event observers and execution

Import `Incidence.Execution.Observers` for the core thematic entry point. For narrower imports use `Incidence.Execution.Observers.EventObserver`, `Incidence.Execution.Observers.EventExecution`, `Incidence.Execution.Observers.EventScan`,
`Incidence.Execution.Observers.EventResources` and `Incidence.Execution.Observers.EventStaging` as needed for the generic
laws. These modules build against Lean core. The Euclid example and the actual
SAT instantiation are separate modules. The [module and theorem map](../../docs/mathematics/execution/event-observer-laws.md)
also records the runner boundary convention, source provenance and benchmark.

### Declared support and erasure

Import [`Incidence.Execution.Observers.EventErasure`](../Incidence/Execution/Observers/EventErasure.lean) for `Program`, `Support`, `Packet.project` and the compiled runner. Give each event kind an occurrence bit and two field bits. The two typed producers are independent functions of the tag and endpoints. Supply a projected update or a `Factors` witness for an existing full update.

- [`Program.run_correct`](../Incidence/Execution/Observers/EventErasure.lean#L188) equates the selected runner with full execution followed by support projection.
- [`Program.compile_correct`](../Incidence/Execution/Observers/EventErasure.lean#L212) connects executable compilation to that runner. [`Program.compile_factorised`](../Incidence/Execution/Observers/EventErasure.lean#L226) uses the factorization witness to recover the full observer’s result.
- Import [`Incidence.Execution.Observers.EventErasureCost`](../Incidence/Execution/Observers/EventErasureCost.lean) for [`Program.compileCosted_eq`](../Incidence/Execution/Observers/EventErasureCost.lean#L350) and [`Program.compiled_zero_instrumentation`](../Incidence/Execution/Observers/EventErasureCost.lean#L401). The former connects the costed interpreter to the executable path and the latter gives zero instrumentation charge for empty support.
- The [countdown controls](../Incidence/Examples/Execution/EventErasureExamples.lean) instantiate the compiler with full, selected and erased observations. The [erasure notes](../../docs/mathematics/execution/event-erasure.md#interface-and-theorem-map) give the projection, product and tariff statements.

## Bounded Mathlib TM0

`Incidence.BoundedTM0` provides the finite table adapter, Post-step
correspondence (`next_relative_iff`), bounded acceptance (`accepts_iff`),
chronological trace certificate (`observed_legal`), observer specialisation
(`compiled_agrees`, `compiled_count`, `compiled_add`), operational charges
(`runFullCosted_result`, `runFullCosted_charge`, `runCompiledCosted_eq`,
`compiled_transitions_eq_trace_length`, `compiled_transitions_le_fuel`,
`compiled_transitions_independent`, `compiled_probe_bound`,
`compiled_lookup_tape_bound`) and
finite window (`Legal.window`, `window_at_horizon`, `window_width`).
`Incidence.BoundedTM0Examples` checks fuel boundaries, tape extension and
observer variants. [Model and tariff](../../docs/mathematics/execution/bounded-tm0.md)


## Native bounded Post construction

`NativePost.reached_refines` relates the actual layered circuit to the bounded interpreter at every named coordinate. `NativePost.final_status` identifies acceptance, rejection, stuckness and fuel exhaustion at cutoff. The canonical request decoder validates the table, Boolean word and unary fuel. For each valid request, `NativePost.Request.construct_valid` gives the accepted encoded formula and its SAT equivalence with a bounded legal accepting run. `construct_erases` gives exact result equality with the reference reduction on all bit lists, and `construct_bound` bounds the charged word/record construction by a polynomial in input bit length, including rejection. [Circuit and controls](../../docs/mathematics/execution/native-post/README.md) · [Cost theorem](../Incidence/NativePost/PostConstructionCost.lean)


### Shared-prefix joins

Two independent extensions of the same stored Native Post prefix have an executable join with the base stored once. The actual ordered rows give an incidence presentation isomorphic to the existing span pushout. Compatible incidence assignments correspond to assignments on the join. Fixed-input evaluation preserves each named output, including repetitions. The exact additive stored-cost discount is the cost of the common prefix. [Shared-prefix joins](../../docs/mathematics/execution/native-post/shared-prefix.md)
