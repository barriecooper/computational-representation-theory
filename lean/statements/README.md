# Lean source by topic

[Mathematical milestone](../../docs/mathematics/milestone.md) · [Candidate notes and reproduction](../../docs/releases/v0.2.0.md)

Source modules use the `CRT` import root and retain their mathematical declaration namespaces. The [live module and role index](../../docs/research/issue-210/live-module-map.csv) maps current sources and their roles. Choose a topic here to find the main source and executable examples before opening its full statement reference.

| Topic | Start with source | Examples and statements |
| --- | --- | --- |
| Incidence and gluing | [Pushout](../CRT/Foundations/Presentations/Pushout.lean) · [Sections](../CRT/Representations/Sections/Core.lean) | [Pushout examples](../CRT/Examples/Foundations/Presentations/PushoutExamples.lean) · [Statements](incidence.md) |
| Projective and graded transport | [Weighted charts](../CRT/Algebraic/Geometry/WeightedChartLiftCost.lean) · [Graded support](../CRT/Algebraic/Geometry/GradedChartSupport.lean) · [Obstruction gluing](../CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean) | [Chart geometry and graded budgets](../../docs/mathematics/incidence/README.md#projective-geometry-and-graded-transport) |
| Coefficient and input deformation | [Register quivers](../CRT/Algebraic/Deformation/Quivers/Transfer.lean) · [Joint replay](../CRT/Algebraic/Deformation/JointReplay.lean) · [Ramification](../CRT/Algebraic/Deformation/Ramification.lean#L81) | [Coefficient tangents and obstructions](../../docs/mathematics/incidence/README.md#coefficient-deformation-and-quiver-representations) |
| Quiver homology | [Diamond source resolution](../CRT/Homological/Quivers/Results/Diamond/SourceResolution.lean) · [Exceptional quotient homology](../CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean#L191) | [Column homology](../../docs/mathematics/incidence/diamond-column-homology.md) |
| Domain-dependent circuits | [Principal EML](../CRT/Analytic/EML/Principal.lean) · [MEL connected gap](../CRT/Analytic/MEL/Results/PowerEight.lean#L68) · [Local cost](../CRT/Analytic/MEL/Results/PowerEight.lean#L61) · [Global cost](../CRT/Analytic/MEL/Results/PowerEight.lean#L39) | [Disk powers](../CRT/Examples/Analytic/EML/DiskPowerExamples.lean) · [Statements](eml.md) |
| Quantitative transformations | [Polynomial lift](../CRT/Transformations/PolynomialLift.lean) · [Reciprocal transport](../CRT/Transformations/PartitionWitness.lean#L133) | [Specialization controls](../CRT/Transformations/Specialization.lean) · [Statements](transformations.md) |
| Boolean circuits and SAT | [Tseitin equisatisfiability](../CRT/Boolean/Circuits/Tseitin.lean#L166) · [Decision correctness](../CRT/SAT/Bounded/Core.lean#L476) | [SAT examples](../CRT/Controls/SAT/Bounded.lean) · [Statements](boolean-sat.md) |
| Observers and bounded machines | [Event execution](../CRT/Execution/Observers/EventExecution.lean) · [Erasure](../CRT/Execution/Observers/EventErasure.lean) · [Bounded TM0](../CRT/Machines/TM0/Core.lean) | [Euclid](../CRT/Examples/Execution/EventExecutionExamples.lean) · [Erasure controls](../CRT/Examples/Execution/EventErasureExamples.lean) · [Statements](execution.md) |
| Native bounded Post | [Construction cost](../CRT/Machines/NativePost/ConstructionCost.lean) | [Native statements](execution.md#native-bounded-post-construction) · [Model and examples](../../docs/mathematics/execution/native-post/README.md) |

[Use and verify the Lean library](../README.md) · [Mathematical topic folders](../../docs/mathematics/README.md)
