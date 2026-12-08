# Lean source by topic

Source modules use the `CRT` import root and retain their mathematical declaration namespaces. Choose a topic here to find the main source and executable examples before opening its full statement reference.

| Topic | Start with source | Examples and statements |
| --- | --- | --- |
| Incidence and gluing | [Pushout](../CRT/Pushout.lean) · [Sections](../CRT/Sections.lean) | [Pushout examples](../CRT/PushoutExamples.lean) · [Statements](incidence.md) |
| Projective and graded transport | [Weighted charts](../CRT/WeightedChartLiftCost.lean) · [Graded support](../CRT/GradedChartSupport.lean) · [Obstruction gluing](../CRT/ChartObstructionGluing.lean) | [Chart geometry and graded budgets](../../docs/mathematics/incidence/README.md#projective-geometry-and-graded-transport) |
| Coefficient and input deformation | [Register quivers](../CRT/ProductWitnessQuiver.lean) · [Joint replay](../CRT/ProductWitnessJointReplay.lean) · [Ramification](../CRT/ProductWitnessRamification.lean#L81) | [Coefficient tangents and obstructions](../../docs/mathematics/incidence/README.md#coefficient-deformation-and-quiver-representations) |
| Quiver homology | [Diamond source resolution](../CRT/DiamondSourceResolution.lean) · [Exceptional quotient homology](../CRT/DiamondQuotientHomology.lean#L191) | [Column homology](../../docs/mathematics/incidence/diamond-column-homology.md) |
| Domain-dependent circuits | [Principal EML](../CRT/PrincipalEML.lean) · [MEL connected gap](../CRT/MulExpLog.lean#L612) · [Local cost](../CRT/MulExpLog.lean#L605) · [Global cost](../CRT/MulExpLog.lean#L474) | [Disk powers](../CRT/PrincipalEMLDiskPowerExamples.lean) · [Statements](eml.md) |
| Quantitative transformations | [Polynomial lift](../CRT/PolynomialLift.lean) · [Reciprocal transport](../CRT/PartitionWitness.lean#L133) | [Specialization controls](../CRT/Specialization.lean) · [Statements](transformations.md) |
| Boolean circuits and SAT | [Tseitin equisatisfiability](../CRT/BooleanCircuit.lean#L299) · [Decision correctness](../CRT/BoundedSAT.lean#L476) | [SAT examples](../CRT/BoundedSATExamples.lean) · [Statements](boolean-sat.md) |
| Observers and bounded machines | [Event execution](../CRT/Execution/Observers/EventExecution.lean) · [Erasure](../CRT/Execution/Observers/EventErasure.lean) · [Bounded TM0](../CRT/BoundedTM0.lean) | [Euclid](../CRT/Examples/Execution/EventExecutionExamples.lean) · [Erasure controls](../CRT/Examples/Execution/EventErasureExamples.lean) · [Statements](execution.md) |
| Native bounded Post | [Construction cost](../CRT/NativePost/PostConstructionCost.lean) | [Native statements](execution.md#native-bounded-post-construction) · [Model and examples](../../docs/mathematics/execution/native-post/README.md) |

[Use and verify the Lean library](../README.md) · [Mathematical topic folders](../../docs/mathematics/README.md)
