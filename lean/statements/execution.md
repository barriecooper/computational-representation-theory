# Certified observers and bounded TM0

[Statement index and pinned verification](../README.md) · [Mathematical reading paths](../../docs/paper-outlines.md)

## Certified event observers and execution

Import `Incidence.EventObserver`, `Incidence.EventExecution`, `Incidence.EventScan`,
`Incidence.EventResources` and `Incidence.EventStaging` as needed for the generic
laws. These modules build against Lean core. The Euclid example and the actual
SAT instantiation are separate modules. The [module and theorem map](../../docs/event-observer-laws.md)
also records the runner boundary convention, source provenance and benchmark.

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
observer variants. [Model and tariff](../../docs/bounded-tm0.md)
