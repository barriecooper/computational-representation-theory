# Lean source by topic

Source modules use the `CRT` import root and retain their mathematical declaration namespaces. Use the statement pages below for precise hypotheses. Each declaration link opens its source.

## Find a result by question

Open a question for the assumptions and defining import. The last link on each line goes straight to the Lean statement. [Try three small clients](../../docs/research/reuse/second-pass.md).

<!-- import-questions -->
### Maps, characters and summands

- [When can a wire quotient preserve every scalar context?](incidence.md#wire-quotients) On a finite-dimensional target, all preparations and a zero common radical separate tensor diagrams. [`complete`](../CRT/Representations/Diagrams/Completeness.lean#L43-L46)
- [Which linear maps come from whole diagram substitutions?](incidence.md#signed-gluing-of-port-rows) For equal output counts and a join tree, test a diagram map for membership in the linear span using support and joint overlaps. [`image_iff`](../CRT/Representations/Morphisms/PortImage.lean#L102-L105)
- [What can a group character tell me?](incidence.md#character-bounds-and-permitted-measurements) For a finite group over the complex numbers, pairing with an irreducible character gives its multiplicity. [`multiplicity`](../CRT/Algebraic/Observation/SimpleColumns.lean#L34-L37)
- [Can the same character hide different product costs?](incidence.md#equal-traces-and-different-budgets) Faithful square-zero radical actions can agree on every trace and characteristic polynomial yet differ in limiting cost. [`separation`](../CRT/Algebraic/Deformation/Lifting/PrimarySeparation.lean#L76-L86)
- [Which summands occur?](incidence.md#summands-and-ordered-repairs) Count copies by composition rank for an indecomposable candidate and a decomposition into indecomposable blocks. [`count`](../CRT/Representations/Summands/Multiplicity.lean#L127-L130)

### Exact and approximate computation

- [How many products suffice for truncated multiplication?](incidence.md#truncated-multiplication) For the first m coefficients with m ≥ 1, polynomial equality needs 2m − 1 exact products. [`truncated_exact_minimum`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L553-L556)
- [How many approximate products suffice?](incidence.md#truncated-multiplication) In coefficient closure with room for degree two, m products suffice and are necessary for the first m coefficients. [`truncated_border_minimum`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L228-L231)
- [Can outputs share products?](incidence.md#bounded-height-shared-quadratic-forms-and-slice-equations) Quadratics can share multiplications exactly when their quadratic parts lie in the span of the same products of linear forms. [`quadratic_tuple_iff_shared_factors`](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean#L278-L286)
- [Can two matrix slices share a minimal schedule?](incidence.md#regular-pencils-and-sharp-approximation) For a regular mixed pencil in even size, exact sharing at half the size requires a paired diagonal form. [`regular_exact_pencil`](../CRT/Algebraic/Deformation/Lifting/PencilTransport.lean#L61-L66)
- [Which solutions lift?](incidence.md#principal-reductions-and-liftability) To lift a solution through powers of a nonzero parameter in an injective presentation into a torsion-free module over a domain, test divisibility of its obstruction class. [`lifts_iff`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L39-L40)

### Repair, stability and numerical design

- [What is the uniform repair cost?](incidence.md#restricted-overlap-and-weighted-subdivision) On a cycle with positive lengths the least uniform rate is absolute total defect divided by total length. [`weighted_repair_iff`](../CRT/Algebraic/Affine/WeightedRepair.lean#L54-L58)
- [What is the quadratic repair cost?](incidence.md#quadratic-overlap-energy-and-relation-limits) On a cycle with positive lengths the harmonic residual costs squared defect divided by total length. [`harmonic_energy`](../CRT/Algebraic/Affine/CycleHarmonic.lean#L60-L64)
- [How stable is a repair?](incidence.md#hodge-elimination-and-penalty-relations) A positive lower gain on the kernel complement bounds error amplification in orthogonal reconstruction. [`reconstruction_stable`](../CRT/Algebraic/Deformation/Lifting/OrthogonalReconstruction.lean#L190-L193)
- [What is the first variation of a program?](incidence.md#witness-coefficient-tangents) Fix the product schedule, coefficients and perturbation. Dual numbers give the linear response. [`J_eq_dual`](../CRT/Algebraic/Deformation/Tangent.lean#L284-L286)
- [What precision does a finite step buy?](incidence.md#finite-network-design) For a centred pair of readings with positive separation, balance bounded cubic drift against joint Euclidean noise. [`centred`](../CRT/Algebraic/Observation/StepRisk.lean#L197-L202)

### Feedback, dispatch and observation

- [How do we close a loop?](incidence.md#feedback-and-finite-dynamics) Test a proposed feedback equilibrium at fixed input by checking whether one delayed tick returns the state. [`equilibrium_iff_one_tick`](../CRT/Execution/Feedback/Delayed.lean#L196-L197)
- [What does it cost to choose a chart?](incidence.md#computational-atlases-and-charged-dispatch) In an ordered computational atlas, charge all failed tests before the first hit, then its test and evaluation. [`dispatch_hit_cost`](../CRT/Execution/Atlases/Dispatch.lean#L162-L167)
- [What survives erasure?](execution.md#declared-support-and-erasure) Selective emission preserves the observer result when its update factors through the retained fields. [`compile_factorised`](../CRT/Execution/Observers/EventErasure.lean#L248-L255)
- [When can we detect a route difference?](incidence.md#path-independent-messages) Under a total cap the first positive sum of projected ranks detects disagreement and gives the minimum independent chord repair cost. [`coupled`](../CRT/Representations/Feedback/PricedDefect.lean#L161-L167)
- [When does a heat atlas save work?](incidence.md#heat-on-variable-meshes) For variable meshes and equal Euler steps, compare the optimal common and first-hit batch bills at fixed accuracy. [`break_even`](../CRT/Algebraic/Observation/HeatDecision.lean#L90-L93)
- [How many fair bits change the purchase?](incidence.md#paid-randomness) At disagreement odds 5/11 two fair bits tie the noisy reader and three allow a strict win on one mean read. [`switch`](../CRT/Algebraic/Observation/BitPurchase.lean#L46-L51)
- [Which sensor can I afford?](incidence.md#stopped-innovations-and-expected-reads) At five units and at least two signs, compare each purchase under expected reads for odds 0 < q ≤ 1 with a fixed tree or a free independent seed. [`decision`](../CRT/Algebraic/Observation/TiltDecision.lean#L47-L55)
- [Which sensor wins under a worst path budget?](incidence.md#conditional-risk-and-sensor-choice) At a quarter flip probability and positive sign count, metered decoding caps every path. Free readout uses another rule. [`wins_iff`](../CRT/Algebraic/Observation/SensorChoice.lean#L131-L134)

### Work and storage

- [How much work and storage does replay require?](incidence.md#work-and-storage-for-replay) This pebbling lower bound counts distinct parents before deletion, even for recomputation with a prepaid bank. [`first_use`](../CRT/Execution/Observers/ReplayBounds.lean#L19-L25)
- [Can I find a shortest plan?](incidence.md#work-and-storage-for-replay) With ordered vertices, finite allowed set, empty start and exact target, search minimizes replay length under a fixed peak or rules out feasibility. [`shortest_spec`](../CRT/Execution/Observers/ReplaySearch.lean#L256-L259)
- [What does a supplied tree decomposition cost?](boolean-sat.md#bounded-interface-sat-and-semantic-summaries) SAT work uses maximum bag size with repetitions. Check the treewidth convention before counting tests. [`work_bounds`](../CRT/SAT/Bounded/Cost.lean#L86-L90)
<!-- end-import-questions -->

### Further reading

- For truncated multiplication compare [mixed cost](incidence.md#mixed-coefficient-cost), [sharp error](incidence.md#full-coefficients-and-conditional-moment-rigidity) and [Fourier limits](incidence.md#subsequential-fourier-rigidity).
- For shared products see [joint actions](incidence.md#normalized-tuples-and-the-regular-action). For summands see [diamonds and ordered repairs](incidence.md#summands-and-ordered-repairs).
- For lifts compare [jets and tensor kernels](incidence.md#principal-reductions-and-liftability), [all centers](incidence.md#all-centers-and-joint-slices) and [retractions](incidence.md#retractions-and-extensions).
- For error control see [weighted subdivision](incidence.md#restricted-overlap-and-weighted-subdivision), [energy and penalties](incidence.md#hodge-elimination-and-penalty-relations) and [precision](incidence.md#precision-sensitive-execution-and-residual-budgets).

[Apply an algebra theorem in Lean](../README.md#use-the-algebra-results)

## Browse by library area

| Topic | Start with source | Examples and statements |
| --- | --- | --- |
| Incidence and gluing | [Pushout](../CRT/Foundations/Presentations/Pushout.lean) · [Sections](../CRT/Representations/Sections/Core.lean) | [Pushout examples](../CRT/Examples/Foundations/Presentations/PushoutExamples.lean) · [Statements](incidence.md) |
| Projective and graded transport | [Weighted charts](../CRT/Algebraic/Geometry/WeightedChartLiftCost.lean) · [Graded support](../CRT/Algebraic/Geometry/GradedChartSupport.lean) · [Obstruction gluing](../CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean) | [Chart geometry and graded budgets](../../docs/mathematics/incidence/README.md#projective-geometry-and-graded-transport) |
| Coefficient and input deformation | [Register quivers](../CRT/Algebraic/Deformation/Quivers/Transfer.lean) · [Joint replay](../CRT/Algebraic/Deformation/JointReplay.lean) · [Ramification](../CRT/Algebraic/Deformation/Ramification.lean#L81) | [Coefficient tangents and obstructions](../../docs/mathematics/incidence/README.md#coefficient-deformation-and-quiver-representations) |
| Quiver homology | [Diamond source resolution](../CRT/Homological/Quivers/Results/Diamond/SourceResolution.lean) · [Exceptional quotient homology](../CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean#L201) | [Column homology](../../docs/mathematics/incidence/diamond-column-homology.md) |
| Domain-dependent circuits | [Principal EML](../CRT/Analytic/EML/Principal.lean) · [MEL connected gap](../CRT/Analytic/MEL/Results/PowerEight.lean#L68) · [Local cost](../CRT/Analytic/MEL/Results/PowerEight.lean#L61) · [Global cost](../CRT/Analytic/MEL/Results/PowerEight.lean#L39) | [Disk powers](../CRT/Examples/Analytic/EML/DiskPowerExamples.lean) · [Statements](eml.md) |
| Quantitative transformations | [Polynomial lift](../CRT/Transformations/PolynomialLift.lean) · [Reciprocal transport](../CRT/Transformations/PartitionWitness.lean#L133) | [Specialization controls](../CRT/Transformations/Specialization.lean) · [Statements](transformations.md) |
| Boolean circuits and SAT | [Tseitin equisatisfiability](../CRT/Boolean/Circuits/Tseitin.lean#L166) · [Decision correctness](../CRT/SAT/Bounded/Core.lean#L476) | [SAT examples](../CRT/Controls/SAT/Bounded.lean) · [Statements](boolean-sat.md) |
| Observers and bounded machines | [Event execution](../CRT/Execution/Observers/EventExecution.lean) · [Erasure](../CRT/Execution/Observers/EventErasure.lean) · [Bounded TM0](../CRT/Machines/TM0/Core.lean) | [Euclid](../CRT/Examples/Execution/EventExecutionExamples.lean) · [Erasure controls](../CRT/Examples/Execution/EventErasureExamples.lean) · [Statements](execution.md) |
| Native bounded Post | [Construction cost](../CRT/Machines/NativePost/ConstructionCost.lean) | [Native statements](execution.md#native-bounded-post-construction) · [Model and examples](../../docs/mathematics/execution/native-post/README.md) |

[Use and verify the Lean library](../README.md) · [Mathematical topic folders](../../docs/mathematics/README.md)
