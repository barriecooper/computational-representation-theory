# Certified observers and bounded TM0

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/execution/README.md)

## Certified event observers and execution

Import `CRT.Execution.Observers` for the core thematic entry point. For narrower imports use `CRT.Execution.Observers.EventObserver`, `CRT.Execution.Observers.EventExecution`, `CRT.Execution.Observers.EventScan`,
`CRT.Execution.Observers.EventResources` and `CRT.Execution.Observers.EventStaging` as needed for the generic
laws. These modules build against Lean core. The Euclid example and the actual
SAT instantiation are separate modules. The [module and theorem map](../../docs/mathematics/execution/event-observer-laws.md)
also records the runner boundary convention, source provenance and benchmark.

### Declared support and erasure

`Incidence.Instrumentation.EventErasure.Program.compile_factorised` equates the compiled and full observed runs for the same fuel, state and accumulator. The update must factor through the projection at **every** accumulator and packet, including skipped events. Agreement on one trace cannot justify discarding a field. This preservation result gives no entitlement to read a field for free.

Import [`CRT.Execution.Observers.EventErasure`](../CRT/Execution/Observers/EventErasure.lean) for `Program`, `Support`, `Packet.project` and the compiled runner. Give each event kind an occurrence bit and two field bits. The two typed producers are independent functions of the tag and endpoints. Supply a projected update or a `Factors` witness for an existing full update.

- [`Program.run_correct`](../CRT/Execution/Observers/EventErasure.lean#L210) equates the selected runner with full execution followed by support projection.
- [`Program.compile_correct`](../CRT/Execution/Observers/EventErasure.lean#L234) connects executable compilation to that runner. [`Program.compile_factorised`](../CRT/Execution/Observers/EventErasure.lean#L251) uses the factorization witness to recover the full observer’s result.
- Import [`CRT.Execution.Observers.EventErasureCost`](../CRT/Execution/Observers/EventErasureCost.lean) for [`Program.compileCosted_eq`](../CRT/Execution/Observers/EventErasureCost.lean#L363) and [`Program.compiled_zero_instrumentation`](../CRT/Execution/Observers/EventErasureCost.lean#L414). The former connects the costed interpreter to the executable path and the latter gives zero instrumentation charge for empty support.
- The [countdown controls](../CRT/Examples/Execution/EventErasureExamples.lean) instantiate the compiler with full, selected and erased observations. The [erasure notes](../../docs/mathematics/execution/event-erasure.md#interface-and-theorem-map) give the projection, product and tariff statements.

## Bounded Mathlib TM0

`CRT.Machines.TM0.Core` provides the finite table adapter, Post-step
correspondence (`next_relative_iff`), bounded acceptance (`accepts_iff`),
chronological trace certificate (`observed_legal`), observer specialisation
(`compiled_agrees`, `compiled_count`, `compiled_add`), operational charges
(`runFullCosted_result`, `runFullCosted_charge`, `runCompiledCosted_eq`,
`compiled_transitions_eq_trace_length`, `compiled_transitions_le_fuel`,
`compiled_transitions_independent`, `compiled_probe_bound`,
`compiled_lookup_tape_bound`) and
finite window (`Legal.window`, `window_at_horizon`, `window_width`).
`CRT.Controls.Machines.TM0` checks fuel boundaries, tape extension and
observer variants. [Model and tariff](../../docs/mathematics/execution/bounded-tm0.md)


## Native bounded Post construction

`NativePost.reached_refines` relates the actual layered circuit to the bounded interpreter at every named coordinate. `NativePost.final_status` identifies acceptance, rejection, stuckness and fuel exhaustion at cutoff. The canonical request decoder validates the table, Boolean word and unary fuel. For each valid request, `NativePost.Request.construct_valid` gives the accepted encoded formula and its SAT equivalence with a bounded legal accepting run. `construct_erases` gives exact result equality with the reference reduction on all bit lists, and `construct_bound` bounds the charged word/record construction by a polynomial in input bit length, including rejection. [Circuit and controls](../../docs/mathematics/execution/native-post/README.md) · [Cost theorem](../CRT/Machines/NativePost/ConstructionCost.lean)


### Shared-prefix joins

Two independent extensions of the same stored Native Post prefix have an executable join with the base stored once. The actual ordered rows give an incidence presentation isomorphic to the existing span pushout. Compatible incidence assignments correspond to assignments on the join. Fixed-input evaluation preserves each named output, including repetitions. The exact additive stored-cost discount is the cost of the common prefix. [Shared-prefix joins](../../docs/mathematics/execution/native-post/shared-prefix.md)

## Conditioned rational dispatch

| Checked declarations | Scope |
| --- | --- |
| `implements`, `trace_controls`, `source_cost_and_storage` | Domain-relative target, overlap priority, boundary and miss, exact charged traces and declared storage. |
| `selected_inverse_le_one`, `original_inverse_unbounded`, `singular_boundary`, `shifted_perturbation`, `stableOnly_comparison` | Marked pivot bounds, boundary solution distinction, right-hand-side error and a cheaper singleton control. |

[Lean source](../CRT/Examples/Complexity/ConditionedAtlas.lean) · [Mathematical exposition](../../docs/mathematics/incidence/observable-geometry-and-resources.md#exact-rational-dispatch-and-conditioning)
