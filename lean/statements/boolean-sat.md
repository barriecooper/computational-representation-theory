# Boolean circuits and bounded-interface SAT

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/boolean-sat/README.md)

[QuadraticCore](../CRT/Boolean/Quadratic/QuadraticCore.lean) needs no chronological search. Use [QuadraticTests](../CRT/Boolean/Quadratic/QuadraticTests.lean) to include prefix covers. Here is the sufficient direction of the linear readout test.

```lean
import CRT.Boolean.Quadratic.QuadraticCore
open Incidence.BooleanQuadratic Module
example {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (Q : QuadraticMap F V W) (T : Submodule F V) (f : Dual F W)
    (h : QuadraticTests.cross Q T ≤ LinearMap.ker f) :
    ∃ d : Dual F T, ∀ t : T, d t = f (Q t) :=
  (QuadraticTests.universal Q T f).mpr h
```

[Pair comparison](../../docs/mathematics/boolean-sat/quadratic-sharing.md#when-can-a-pair-save-a-product) · [adapted_complement](../CRT/Boolean/Quadratic/PairGeometry.lean) · [budget](../CRT/Boolean/Quadratic/PairCost.lean) · [rigid](../CRT/Boolean/Quadratic/Rigidity.lean) · [local_bound](../CRT/Boolean/Quadratic/PairRestriction.lean) · [circuit_comparison](../CRT/Boolean/Quadratic/PairFrontier.lean) · [Blocks.bounds](../CRT/Boolean/Quadratic/PairBlocks.lean)

[Conventional optimum](../../docs/mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) · [XAG.exact_iff](../CRT/Boolean/Quadratic/XAG.lean) · [XAG.coordinates](../CRT/Boolean/Quadratic/Transport.lean) · [XAG.circuit_gap and family](../CRT/Boolean/Quadratic/CircuitGap.lean)

[Quadratic AND complexity and shared wedge covers](../../docs/mathematics/boolean-sat/quadratic-sharing.md) · [Proof modules](../CRT/Boolean/Quadratic)

[Chronological defect and cancellation](../../docs/mathematics/boolean-sat/chronological-defect.md) · [Common replacement criterion](../CRT/Boolean/Quadratic/Anchor.lean)

## Boolean circuits and Tseitin CNF

| Statement | Checked declarations |
| --- | --- |
| Full fixed-basis ranked DAG adapter and ordered ports | `Circuit.ofOperandDAG`, `decodeRow_operands`, `Node.operands_map` |
| Whole-assignment existence and uniqueness, incidence equivalence, section | `Circuit.existsUnique_equations`, `Circuit.incidenceEquiv`, `Circuit.incidence_occurrence`, `Circuit.evaluationSection_observe`, `Examples.sharing_restriction` |
| All-row schedule and stored gate budget | `Circuit.order_perm`, `Circuit.execute_correct`, `Circuit.charged_execution_count`, `Examples.sharing_cost`, `Examples.sharing_within` |
| Tseitin clauses, fixed inputs and existential projection | `Node.clauses_correct`, `Circuit.cnf_correct`, `Circuit.fixedInput_correct`, `Circuit.fixedInput_exists`, `Circuit.fixedInput_unique`, `Circuit.equisatisfiable` |
| Declared variable universe, clause and literal bounds, controls | `Circuit.variable_count`, `Circuit.emitted_bounds`, `Examples.sharing_satisfiable`, `Examples.constantLeaf_unused_gate`, `Examples.constantLeaf_false_unsat`, `Examples.contradiction_unsat` |

These declarations share the `Incidence.BooleanCircuit` namespace. Use [Core](../CRT/Boolean/Circuits/Core.lean) for equations and schedules, [OperandDAG](../CRT/Boolean/Circuits/OperandDAG.lean) for the adapter, [Representation](../CRT/Boolean/Circuits/Representation.lean) for incidence and witness costs, [Tseitin](../CRT/Boolean/Circuits/Tseitin.lean) for CNF and [worked examples](../CRT/Examples/Boolean/Circuits.lean) for the concrete circuits. The model, binary serialization bound and cost distinctions are in the [Boolean circuit notes](../../docs/mathematics/boolean-sat/boolean-circuits.md).

## Bounded-interface SAT and semantic summaries

- `BoundedSAT.Tree.validCheck_iff`, `extends_fork` and `extends_fork_pullback` certify the decomposition checks and the semantic join on shared positions.
- `BoundedSAT.Tree.rows_distinct`, `mem_table` and `decideSAT_correct` certify candidate filtering and root nonemptiness. `BoundedSAT.Examples.tseitinTree_correct` connects the solver to circuit satisfiability.
- `BoundedSAT.Tree.runWithObserver_rows` and `runWithObserver_independent` certify the ordered result for arbitrary observers. `observedCounts_eq` identifies each additive counter with the accepted `countedTable` specification. `observedCounts_work`, `observedCounts_width` and `observedCounts_logarithmic_width` transport the six bounds. The storage readouts still use `countedTable`.
- `Instrumentation.EventObserver.fold_product`, `fold_project` and `fold_trace` give the generic stream interpretation laws. See the [observer source and benchmark record](../../docs/mathematics/execution/certified-event-observers.md).
- `SATSummary.eval_compile`, `pinned_query`, `card_relations` and `summary_bits` certify the pinning lower bound. `equality_clause_count`, `equality_clauses_binary`, `eval_equality` and `rectangle_count` certify the compact equality control.

See the [representation, costs and benchmark](../../docs/mathematics/boolean-sat/bounded-interface-sat.md).


## Compact affine boundary summaries

`AffineSummary.canonical_option_unique` identifies optional canonical records from their boundary relations. `relationEquiv` classifies actual graph relations, `relation_count` gives the weighted count, and `even4_not_graph` separates graph summaries from affine relations invariant under complement. [Classification and controls](../../docs/mathematics/boolean-sat/affine-summary-classification.md)

`AffineSummary.summarize_correct` characterizes the rows that extend to a full binary edge-difference solution. The solved partition agrees with connectivity, and the compact summary contributes one independent bit per represented component. `compose_correct` characterizes conjunction under the supplied slot maps followed by existential projection. The specialized graph-union bridge agrees with incidence assignment projection and tests vanishing of the interface obstruction. [Representation, verification and SAT comparison](../../docs/mathematics/boolean-sat/affine-boundary-summaries.md)

## Effective affine rows

`AffineRows.echelon_independent` checks that the compact coefficient rows realize arbitrary target values. `summarize_correct`, `summarize_failure` and `summarize_lift` give exact projection, rejection and witness recovery. `compose_graph` compares the effective composition with the existing graph implementation. `matrix_code_bound` and `lift_advice_bound` bound different fixed-length interfaces. The disjoint hidden-block equivalence gives matched examples with exponentially different fiber sizes. [Experiment and costs](../../docs/mathematics/boolean-sat/affine-row-calibration.md)
