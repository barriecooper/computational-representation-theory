# Architecture

Finite typed syntax and its ordered incidence ports are distinct from assignments, sections and observable functions. Keep internal witnesses available for gluing and transport, and retain the syntax for stored-cost and witness-class comparisons. [Incidence statements](lean/statements/incidence.md)

The Lean package exposes the aggregate [`Incidence` import](lean/Incidence.lean). The narrower entry points below are existing modules and carry their ordinary transitive dependencies. [Pinned verification and full statement reference](lean/README.md)

The [Issue #210 assessment](docs/research/issue-210/README.md) records the baseline module map. The [execution migration](docs/research/issue-210/execution.md) records the observer paths. The [deformation checkpoint](docs/research/issue-210/deformation.md) records the generic and concrete witness boundaries.

| Use | Import |
| --- | --- |
| Assignment gluing and boundaries | `Incidence.Pushout`, `Incidence.Sections`, `Incidence.HolomorphicSections` |
| Ranked analytic witnesses and cost | `Incidence.PrincipalEML`, `Incidence.PrincipalEMLLogDiskPower`, `Incidence.MulExpLog` |
| Polynomial lifts and specialization | `Incidence.PolynomialLift`, `Incidence.PartitionWitness`, `Incidence.Specialization` |
| Projective charts, graded spans and ramification | [Weighted chart lifts](lean/Incidence/WeightedChartLiftCost.lean), [graded support](lean/Incidence/GradedChartSupport.lean), [input-lift obstructions](lean/Incidence/ProductWitnessRamification.lean) |
| Coefficient deformation and replay | `Incidence.Algebraic.Deformation` for the generic layer · [Coefficient jets](docs/mathematics/incidence/witness-coefficient-tangents.md), [joint replay](lean/Incidence/ProductWitnessJointReplay.lean), [relative obstructions](lean/Incidence/ProductWitnessRelativeObstruction.lean) |
| Linearized quiver representations and homology | [Register quivers](lean/Incidence/ProductWitnessQuiver.lean), [diamond projective columns](lean/Incidence/DiamondProjectiveColumns.lean), [quotient homology](lean/Incidence/DiamondQuotientHomology.lean) |
| Circuit equations and SAT | `Incidence.BooleanCircuit`, `Incidence.BoundedSAT`, `Incidence.SATSummary` |
| Generic observer, runner, scan, resources and staging | `Incidence.Execution.Observers` or its individual leaf modules |
| Selective erasure and its cost model | `Incidence.Execution.Observers.EventErasure`, `Incidence.Execution.Observers.EventErasureCost` |
| Worked Euclid and countdown, or the separate machine pilot | `Incidence.Examples.Execution`, `Incidence.BoundedTM0` |
| Native bounded Post and encoded SAT | [Construction cost](lean/Incidence/NativePost/PostConstructionCost.lean), [shared-prefix joins](lean/statements/execution.md#shared-prefix-joins) |

The [dependency atlas](https://github.com/barriecooper/lean-dependency-atlas) may require separate repository access. Use its extracted Lean dependency information to investigate formal imports and dependencies. The [mathematics guide](docs/mathematics/README.md) follows curated connections between models, examples and open questions.

For executable presentations, define semantic events in the authoritative implementation and derive specialized runners from observer support where the checked staging interfaces apply. Distinguish fuelled transition runs from structural scans. Keep declared tariffs, native measurements and bit-complexity claims separate. [Observer laws](docs/mathematics/execution/event-observer-laws.md)

Native bounded Post belongs to the ordinary Incidence library. Its ordered net and block interfaces retain the graph and its named outputs, and its controls and private declarations participate in the standard build and transitive audit. Frontier remains an independently certified historical comparison in Git. [Native Post](docs/mathematics/execution/native-post/README.md) · [Frontier archive and validation](docs/research/machine-foundation-validation.md)

The [programme](docs/research/programme.md) contains proposed designs and open choices. The [roadmap](ROADMAP.md) contains current priorities. Lean implementation outside an approved commission, new pins and CI scope changes require researcher approval.
