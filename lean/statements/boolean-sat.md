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

[Yuki Obuchi’s earlier example](../../docs/mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) has six inputs and five quadratic Boolean outputs. With free XOR, the unrestricted minimum is six ANDs and the one-layer minimum seven. For [CRT’s distinct map](../../docs/mathematics/boolean-sat/quadratic-sharing.md#comparing-the-two-examples), [`Separation.six_vs_seven`](../CRT/Boolean/Quadratic/Separation.lean#L515) proves both least counts for traces. [`XAG.circuit_gap`](../CRT/Boolean/Quadratic/CircuitGap.lean#L17) transfers both to shared ordered circuits. The rank comparison uses finite replay and a paper argument. General pair equality remains open here.

[XAG.exact_iff](../CRT/Boolean/Quadratic/XAG.lean) · [XAG.coordinates](../CRT/Boolean/Quadratic/Transport.lean) · [XAG.circuit_gap and family](../CRT/Boolean/Quadratic/CircuitGap.lean)

[Quadratic AND complexity and shared wedge covers](../../docs/mathematics/boolean-sat/quadratic-sharing.md) · [Proof modules](../CRT/Boolean/Quadratic)

[Chronological defect and cancellation](../../docs/mathematics/boolean-sat/chronological-defect.md) · [Common replacement criterion](../CRT/Boolean/Quadratic/Anchor.lean)

## Cubic pencils on binary pins

[Argument and circuit masks](../../docs/mathematics/boolean-sat/quadratic-sharing.md#how-much-does-a-cubic-pencil-cost) · [Issue #462](https://github.com/barriecooper/computational-representation-theory/issues/462) · [Independent replay](../../docs/mathematics/boolean-sat/cubic-check.py)

[Two-column argument](../../docs/mathematics/boolean-sat/quadratic-sharing.md#why-two-cubic-columns-need-nine-ands) · [Issue #464](https://github.com/barriecooper/computational-representation-theory/issues/464)

Start with `Triples.circuitTwo` for the exact minimum of nine shared ANDs on twelve pins. The lower bound uses the same suffix across a family of affine slices. The upper bound is the existing parallel bank.

For four columns see `Triples.benchmark`. Its lower bound quantifies over every exact shared AND count for the two outputs on the original 24 pins. Its witnesses use 18 gates. The parallel optimum is exact. For unrestricted gates the costs 16 and 17 are undecided.

```lean
import CRT.Boolean.Quadratic.CubicDecision
import CRT.Boolean.Quadratic.CubicCompatibility
open Incidence.BooleanQuadratic Incidence.BooleanQuadratic.Pairs

#check indexedPrescriptions
#check Cubic.extension
#check Cubic.exhaustion
#check Cubic.simultaneous
#check Tail.obstruction
#check Axial.strictTests
#check fourGateBound
#check Triples.twoColumns

example : IsLeast {s | XAG.Realizes false (Triples.outputs 2) s} 9 :=
  Triples.circuitTwo

example : ¬ XAG.Realizes false (Triples.outputs 2) 8 :=
  fun h => (by decide : ¬ 9 ≤ 8) (Triples.circuitTwo.2 h)

#check Orbit.Scale.spanning
#check PolarTurn.chainPrice
#check Cubic.price
#check Triples.interval

example {s : ℕ} (h : XAG.Realizes false (Triples.outputs 4) s) : 16 ≤ s :=
  Triples.benchmark.1 s h

example : ¬ XAG.Realizes false (Triples.outputs 4) 14 := by
  intro h
  exact (by decide : ¬ 16 ≤ 14) (Triples.benchmark.1 14 h)

example : XAG.Realizes false (Triples.outputs 4) 18 := Triples.benchmark.2.1

example : IsLeast {s | XAG.Realizes true (Triples.outputs 4) s} 18 :=
  Triples.benchmark.2.2

example : IsLeast {s | XAG.Realizes false (Triples.outputs 1) s} 5 :=
  ⟨(Triples.interval 1).2.1, (Triples.interval 1).2.2⟩
```

| Step | Checked source in `Incidence.BooleanQuadratic.Pairs` |
| --- | --- |
| Exact decision | [CubicDecision](../CRT/Boolean/Quadratic/CubicDecision.lean) `Triples.extra`, `twoColumns`, `circuitTwo` connect all ordered histories to the original pins. |
| General exclusion | [FourGateBound](../CRT/Boolean/Quadratic/FourGateBound.lean) `fourGateBound` uses the [prefix split](../CRT/Boolean/Quadratic/PrefixSplit.lean), [short case](../CRT/Boolean/Quadratic/ShortPrice.lean) and [last gate](../CRT/Boolean/Quadratic/PairFrontier.lean). |
| Common suffix | [GridRows](../CRT/Boolean/Quadratic/GridRows.lean) `Grid.presentThree` and [CommonTail](../CRT/Boolean/Quadratic/CommonTail.lean) `Tail.obstruction` compare translates in the same window using [TailLift](../CRT/Boolean/Quadratic/TailLift.lean) `advance`. |
| Active pairs | [AxisColour](../CRT/Boolean/Quadratic/AxisColour.lean) `Axial.colour`, `omitMissing` and [ActivePlanes](../CRT/Boolean/Quadratic/ActivePlanes.lean) `classify`, `tests` apply `Orbit.Grade.choose` in units of one. |
| Scalar losses | [StrictSlice](../CRT/Boolean/Quadratic/StrictSlice.lean) `Axial.strictLoss`, `strictTests` exhibit one slice with three strict price losses relative to the codimension bound. |
| Equality and extension | [CubicCompatibility](../CRT/Boolean/Quadratic/CubicCompatibility.lean) `Cubic.extension`, `exhaustion`, `simultaneous` address raw choices and actual pins separately from the decision. |
| Fix representatives, then pin | [FibreRows](../CRT/Boolean/Quadratic/FibreRows.lean) `indexedPrescriptions`, `prescriptions`, `Orbit.Scale.clear` handle arbitrary ordered stores with no common silent direction. |
| Select one row per pair | [OrbitChoice](../CRT/Boolean/Quadratic/OrbitChoice.lean) `Orbit.Scale.spanning` needs an extensive sum-preserving enlargement with integral rank units of size at least two. [CubicOrbit](../CRT/Boolean/Quadratic/CubicOrbit.lean) `Cubic.scale` supplies units of three. |
| Count the overlap | [PolarOverlap](../CRT/Boolean/Quadratic/PolarOverlap.lean) `PolarTurn.overlap`, `disjoint`, `count`, `half` separate image intersection from the cubic recurrence. |
| Longer chains | [TurnChain](../CRT/Boolean/Quadratic/TurnChain.lean) `gain`, `chainBound`, `chainPrice` use successive row spans. The price needs both `Returns` and `Scale`. The general irreducible-polynomial specialization is on paper. |
| Cubic price | [CubicPrice](../CRT/Boolean/Quadratic/CubicPrice.lean) `Cubic.returns`, `third`, `price` need the cubic identity, linked polar maps and injectivity of the first form. |
| Construction | [CubicBank](../CRT/Boolean/Quadratic/CubicBank.lean) `Triples.recipe` proves the shared and separate bank identities for arbitrary linear observations, using the [common-part formula](../CRT/Boolean/Quadratic/PairCost.lean). |
| Actual circuits | [TripleDecision](../CRT/Boolean/Quadratic/TripleDecision.lean) `Triples.relation`, `link`, `faithful`, `prices`, `interval`, `benchmark` discharge all hypotheses and apply [XAG.exact_iff](../CRT/Boolean/Quadratic/XAG.lean) on the specified pins. |

## The exact column price

[Proof and cost model](../../docs/mathematics/boolean-sat/quadratic-sharing.md#can-nonlinear-sharing-beat-three-ands-per-column) · [Issue #460](https://github.com/barriecooper/computational-representation-theory/issues/460) · [Independent controls](../../docs/mathematics/boolean-sat/pencil-check.py)

Start at `Incidence.BooleanQuadratic.Pairs.Blocks.circuitOptimum`. Its first component supplies an ordered circuit. Its second lower-bounds the count of any such circuit. Both use every original pin and both output functions. The pencil bound needs an injective second polar map and a turn relating it to the first. There is no hypothesis on the degrees of the intermediate registers.

| Checked step | Declaration and scope |
| --- | --- |
| Selection with dependencies | [OrbitChoice](../CRT/Boolean/Quadratic/OrbitChoice.lean) `Orbit.selectReserve` preserves the common allowance on all subsets. `Orbit.spanning` needs the binary span of both lists to be full. |
| Prescribed constraints | [FibreRows](../CRT/Boolean/Quadratic/FibreRows.lean) `prescribed` finds an affine slice with spanning annihilator orbits for any jointly essential store. Uses [Programs](../CRT/Boolean/Quadratic/Programs.lean) `Trace`, `readout`, [Wedges](../CRT/Boolean/Quadratic/Wedges.lean) `affine_parts` and [Pinning](../CRT/Boolean/Quadratic/Pinning.lean) `cutDim`. |
| Polar images | [PencilFibre](../CRT/Boolean/Quadratic/PencilFibre.lean) `Pencil.separate`, `quarter`, `price` prove joint independence, the common isotropic dimension bound and the unrestricted gate bound. Uses [PencilSlice](../CRT/Boolean/Quadratic/PencilSlice.lean) `Pencil`, [Scalar](../CRT/Boolean/Quadratic/Scalar.lean) `form` and [Polarization](../CRT/Boolean/Quadratic/Polarization.lean) `pullback`. |
| Ordered circuits | [BlockDecision](../CRT/Boolean/Quadratic/BlockDecision.lean) `Blocks.optimum`, `circuitOptimum`, `circuitTwelve` use [PairBlocks](../CRT/Boolean/Quadratic/PairBlocks.lean) `upper`, [XAG](../CRT/Boolean/Quadratic/XAG.lean) `exact_iff` and [Transport](../CRT/Boolean/Quadratic/Transport.lean) `substitute`. |
| Alternative cuts | [TailLift](../CRT/Boolean/Quadratic/TailLift.lean) `Tail.survivors` lower-bounds the common radical. `Tail.liftModulo` accounts for the radical under a window hypothesis. [PencilPrice](../CRT/Boolean/Quadratic/PencilPrice.lean) `Pencil.gridLift` applies the earlier independent-grid argument at variable prefix length. |

The telescoping count of exceptional drops, offset example, coordinate interpretation and certificate costs are explained on paper. The new lower bound bypasses the need to bound the later uses of an exceptional gate. It gives no unrestricted perimeter theorem. To try the following reader, save it as `/tmp/reader460.lean` and run `scripts/lean-dev exec lake env lean /tmp/reader460.lean`.

```lean
import CRT.Boolean.Quadratic.BlockDecision
open Incidence.BooleanQuadratic Incidence.BooleanQuadratic.Pairs

#check Orbit.spanning
#check prescribed
#check Tail.survivors
#check Pencil.gridLift
#check Pencil.quarter
#check Pencil.price
#check Blocks.circuitOptimum

example : ¬ XAG.Realizes false (Blocks.outputs 4) 11 := by
  intro h
  exact (by decide : ¬ 12 ≤ 11) (Blocks.circuitTwelve.2 h)

example : XAG.Realizes false (Blocks.outputs 4) 12 :=
  Blocks.circuitTwelve.1

example : IsLeast {k | XAG.Realizes false (Blocks.outputs 3) k} 9 :=
  Blocks.circuitOptimum 3
```

## Nine ANDs for three columns

[Argument and limits](../../docs/mathematics/boolean-sat/quadratic-sharing.md#why-do-three-columns-require-nine-ands) · [Replay](../../docs/mathematics/boolean-sat/pencil-check.py) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/458)

The following results are proved in Lean in `Incidence.BooleanQuadratic.Pairs`. Each implication has its stated hypotheses. The block decision discharges them all.

| Step | Source and scope |
| --- | --- |
| Cut and count | [TailSpace](../CRT/Boolean/Quadratic/TailSpace.lean) `cut`, `Quiet.step` and `Fresh.low` handle arbitrary ordered continuations. |
| Joint extraction | [TailLift](../CRT/Boolean/Quadratic/TailLift.lean) `Window` and `Tail.lift` use a shared bank for quadratic errors and a slice with zero common radical of dimension at least twice the remaining count. Applies to arbitrary tuples. |
| Prefix alternatives | [ZeroRegion](../CRT/Boolean/Quadratic/ZeroRegion.lean) `Axes.repair`, `Window.extend`, [Pinning](../CRT/Boolean/Quadratic/Pinning.lean) `Grid.pin`, [PrefixSplit](../CRT/Boolean/Quadratic/PrefixSplit.lean) `dichotomy`. The short alternative is excluded for the stated prices by [ShortPrice](../CRT/Boolean/Quadratic/ShortPrice.lean) `slicePrice` and `rejectShort` using `last_gate`. |
| Selecting the slice | [GridRows](../CRT/Boolean/Quadratic/GridRows.lean) `Grid.present` gives the subset ranks and offsets. [OrbitChoice](../CRT/Boolean/Quadratic/OrbitChoice.lean) `Orbit.select` and [PencilSlice](../CRT/Boolean/Quadratic/PencilSlice.lean) `Grid.full` prove existence for the specified turn on the dual. |
| Unrestricted minimum | [PencilPrice](../CRT/Boolean/Quadratic/PencilPrice.lean) `Pencil.lower` and `circuitLower` exclude two gates of slack. [BlockDecision](../CRT/Boolean/Quadratic/BlockDecision.lean) `Blocks.pencil`, `nine`, `circuitNine` and `circuitFamily` combine the lower result with [PairBlocks](../CRT/Boolean/Quadratic/PairBlocks.lean) `upper` and `prices`. [Transport](../CRT/Boolean/Quadratic/Transport.lean) and [XAG](../CRT/Boolean/Quadratic/XAG.lean) connect the row presentation to the conventional circuit with one pin per row and column. |

The Walsh branch example, the limits of the derivative argument and the cost of replay are paper explanations with independent finite controls. Neither general pair equality nor unrestricted perimeter is assumed or concluded.

```lean
import CRT.Boolean.Quadratic.BlockDecision
open Incidence.BooleanQuadratic Incidence.BooleanQuadratic.Pairs
#check Tail.lift
#check Pencil.lower
#check Blocks.circuitNine

example : ¬ XAG.Realizes false (Blocks.outputs 3) 8 := by
  intro h
  exact (by decide : ¬ 9 ≤ 8) (Blocks.circuitNine.2 h)

example : XAG.Realizes false (Blocks.outputs 3) 9 :=
  Blocks.circuitNine.1

example {k : ℕ} (h : XAG.Realizes false (Blocks.outputs 4) k) : 11 ≤ k :=
  Blocks.circuitFamily (by decide) h
```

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

**What does a supplied tree decomposition cost?** For Boolean satisfiability (SAT), `import CRT.SAT.Bounded.Cost`. Supply the binary tree with clause lists at their owners and a bound k on [width](../CRT/SAT/Bounded/Core.lean#L41-L43). This is the maximum bag list length, including repeats. With distinct entries, bag size k corresponds to the usual tree decomposition width k minus one for a nonempty largest bag. There is no minimization over decompositions as in graph treewidth.

[`Incidence.BoundedSAT.Tree.work_bounds`](../CRT/SAT/Bounded/Cost.lean#L86-L90) charges at most `2^k` candidates per node and `2^k` inspections per literal occurrence. Each edge costs at most `4^k` pair tests and k times that many bit comparisons. The [width-three client](../../docs/research/library-audit/client/Width.lean.in) combines the last two bounds to get 256 per edge. These operation counts give no wall-clock estimate. They require no validity premise and neither find nor validate the tree. Check [validity](../CRT/SAT/Bounded/Core.lean#L528) separately before using the solver's semantic guarantee.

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
