# Architecture

Finite typed syntax and its ordered incidence ports are distinct from assignments, sections and observable functions. Keep internal witnesses available for gluing and transport, and retain the syntax for stored-cost and witness-class comparisons. [Incidence statements](lean/statements/incidence.md)

The `crt` Lake package exposes the aggregate [`CRT` import](lean/CRT.lean). The narrower entry points below are existing modules and carry their ordinary transitive dependencies. [Pinned verification and full statement reference](lean/README.md)

The [mathematical introduction](docs/mathematics/introduction.md) explains why the topics belong together. The [mathematical overview](docs/mathematics/overview.md) and [worked guide](docs/mathematics/README.md) explain the mathematics behind these paths. The [integration record](docs/research/issue-210/integration.md) traces the checked migration from its baseline.

The [Boolean, SAT and machine checkpoint](docs/research/issue-210/machines.md) maps circuit semantics, solver interfaces and executable controls. The [foundations and homology checkpoint](docs/research/issue-210/foundations.md) maps syntax, witnesses and transformations. The [analytic checkpoint](docs/research/issue-210/analytic.md) records the section and MEL splits. The [live module and role index](docs/research/issue-210/live-module-map.csv) and [algebraic checkpoint](docs/research/issue-210/algebraic.md) record the topical paths. The [CRT root migration](docs/research/issue-210/crt-root.md) gives the import and file map. The [Issue #210 assessment](docs/research/issue-210/README.md) records the baseline module map. The [execution migration](docs/research/issue-210/execution.md) records the observer paths. The [deformation checkpoint](docs/research/issue-210/deformation.md) records the generic and concrete witness boundaries.

| Use | Import |
| --- | --- |
| Assignment gluing and boundaries | `CRT.Foundations.Presentations`, `CRT.Representations.Sections`, `CRT.Analytic.Sections` |
| Ranked analytic witnesses and cost | `CRT.Analytic.EML.Principal`, `CRT.Analytic.EML.Results.LogDiskPower`, `CRT.Analytic.MEL` |
| Polynomial lifts and specialization | `CRT.Transformations.PolynomialLift`, `CRT.Transformations.PartitionWitness`, `CRT.Transformations.Specialization` |
| Projective charts, graded spans and ramification | [Weighted chart lifts](lean/CRT/Algebraic/Geometry/WeightedChartLiftCost.lean), [graded support](lean/CRT/Algebraic/Geometry/GradedChartSupport.lean), [input-lift obstructions](lean/CRT/Algebraic/Deformation/Ramification.lean) |
| Affine boundary and family theory | `CRT.Algebraic.Affine` |
| Algebraic product programs and filtered spans | `CRT.Algebraic.Programs` |
| Coefficient deformation and replay | `CRT.Algebraic.Deformation` for the generic layer · [Coefficient jets](docs/mathematics/incidence/witness-coefficient-tangents.md), [joint replay](lean/CRT/Algebraic/Deformation/JointReplay.lean), [relative obstructions](lean/CRT/Algebraic/Deformation/RelativeObstruction.lean) |
| General regular columns and character modules | `CRT.Homological.ProjectiveColumns`, `CRT.Homological.ColumnHom` |
| Linearized quiver representations and homology | [Register quivers](lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean), [diamond projective columns](lean/CRT/Homological/Quivers/Results/Diamond/ProjectiveColumns.lean), [quotient homology](lean/CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean) |
| Circuit equations and SAT | `CRT.Boolean.Circuits.Core`, `CRT.Boolean.Circuits.Tseitin`, `CRT.SAT.Bounded.Core` |
| Generic observer, runner, scan, resources and staging | `CRT.Execution.Observers` or its individual leaf modules |
| Selective erasure and its cost model | `CRT.Execution.Observers.EventErasure`, `CRT.Execution.Observers.EventErasureCost` |
| Worked Euclid and countdown, or the bounded TM0 adapter | `CRT.Examples.Execution`, `CRT.Machines.TM0.Core` |
| Native bounded Post and encoded SAT | [Construction cost](lean/CRT/Machines/NativePost/ConstructionCost.lean), [shared-prefix joins](lean/statements/execution.md#shared-prefix-joins) |

The [dependency atlas](https://github.com/barriecooper/lean-dependency-atlas) may require separate repository access. Use its extracted Lean dependency information to investigate formal imports and dependencies. The [mathematics guide](docs/mathematics/README.md) follows curated connections between models, examples and open questions.

For executable presentations, define semantic events in the authoritative implementation and derive specialized runners from observer support where the checked staging interfaces apply. Distinguish fuelled transition runs from structural scans. Keep declared tariffs, native measurements and bit-complexity claims separate. [Observer laws](docs/mathematics/execution/event-observer-laws.md)

Native bounded Post belongs to the ordinary CRT library. Its ordered net and block interfaces retain the graph and its named outputs, and its controls and private declarations participate in the standard build and transitive audit. Frontier remains an independently certified historical comparison in Git. [Native Post](docs/mathematics/execution/native-post/README.md) · [Frontier archive and validation](docs/research/machine-foundation-validation.md)

The [programme](docs/research/programme.md) contains proposed designs and open choices. The [roadmap](ROADMAP.md) contains current priorities. Lean implementation outside an approved commission, new pins and CI scope changes require researcher approval.
