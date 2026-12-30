# Lean source by topic

Source modules use the `CRT` import root and retain their mathematical declaration namespaces. Use the statement pages below for precise hypotheses. Each declaration link opens its source.

## Find a result by question

<!-- import-questions -->
- [How much work and storage does replay require?](incidence.md#work-and-storage-for-replay) Use pebbling bounds for recomputation with a prepaid bank. [`first_use`](../CRT/Execution/Observers/ReplayBounds.lean#L19-L25)
- [Which sensor can I afford?](incidence.md#stopped-innovations-and-expected-reads) Compare expected reads with the worst path under an observation law. [`decision`](../CRT/Algebraic/Observation/TiltDecision.lean#L47-L55)
- [What does a supplied tree decomposition cost?](boolean-sat.md#bounded-interface-sat-and-semantic-summaries) Check the SAT treewidth convention and bag size before counting tests. [`work_bounds`](../CRT/SAT/Bounded/Cost.lean#L86-L90)
<!-- end-import-questions -->

- Which linear maps come from whole diagram substitutions? [Signed gluing of port rows](incidence.md#signed-gluing-of-port-rows).

- How many products suffice? [Truncated multiplication](incidence.md#truncated-multiplication), [mixed cost](incidence.md#mixed-coefficient-cost), [sharp error](incidence.md#full-coefficients-and-conditional-moment-rigidity) and [Fourier limits](incidence.md#subsequential-fourier-rigidity).
- Can outputs share products? [Regular pencils](incidence.md#regular-pencils-and-sharp-approximation) and [joint actions](incidence.md#normalized-tuples-and-the-regular-action).
- Which summands occur? [Composition rank, diamonds and ordered repairs](incidence.md#summands-and-ordered-repairs).

- Which solutions lift? [Jets and tensor kernels](incidence.md#principal-reductions-and-liftability), [all centers](incidence.md#all-centers-and-joint-slices) and [retractions](incidence.md#retractions-and-extensions).
- How stable is a repair? [Weighted subdivision](incidence.md#restricted-overlap-and-weighted-subdivision) and [energy and penalties](incidence.md#hodge-elimination-and-penalty-relations).
- How do we close a loop or choose a chart? [Feedback](incidence.md#feedback-and-finite-dynamics), [dispatch](incidence.md#computational-atlases-and-charged-dispatch) and [precision](incidence.md#precision-sensitive-execution-and-residual-budgets).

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
