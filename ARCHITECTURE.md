# Architecture

The Lean library separates the description of a computation from its solutions and the answer it reports. The `CRT` import prefix stands for Computational representation theory.

- **Foundations** describe wires, operations and their order. **Representations** attach assignments and expose inputs and outputs. Keep the assignments when joining computations and the syntax when counting stored operations.
- **Algebraic**, **Analytic**, **Homological** and **Transformations** study how costs and solutions change under maps, limits and specialization.
- **Boolean**, **Execution** and **Machines** supply solver and runner models. **Examples** exercise the interfaces on concrete computations.

## Choose an import

The `crt` Lake package exposes the aggregate [`CRT` import](lean/CRT.lean). The narrower entry points below are existing modules and carry their ordinary transitive dependencies. [Pinned verification and full statement reference](lean/README.md)

| Use | Import |
| --- | --- |
| Truncated multiplication and sharp error | `CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication`, `CRT.Algebraic.Deformation.Lifting.FourierLimit` |
| Regular pencils, splitting and paired frames | `CRT.Algebraic.Deformation.Lifting.PencilTransport`, `CRT.Algebraic.Deformation.Lifting.ModuleReflection`, `CRT.Algebraic.Deformation.Lifting.PairedFrames` |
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

The [dependency atlas](https://github.com/barriecooper/lean-dependency-atlas) may require separate repository access. Use its extracted Lean dependency information to investigate formal imports and dependencies. The [mathematical topic directory](docs/mathematics/README.md) follows curated connections between models, examples and open questions.

For executable presentations, define semantic events in the authoritative implementation and derive specialized runners from observer support where the checked staging interfaces apply. Distinguish fuelled transition runs from structural scans. Keep declared tariffs, native measurements and bit-complexity claims separate. [Observer laws](docs/mathematics/execution/event-observer-laws.md)

Native bounded Post belongs to the ordinary CRT library. Its ordered net and block interfaces retain the graph and its named outputs, and its controls and private declarations participate in the standard build and transitive audit. Frontier remains an independently certified historical comparison in Git. [Native Post](docs/mathematics/execution/native-post/README.md) · [Frontier archive and validation](docs/research/machine-foundation-validation.md)

The [programme](docs/research/programme.md) contains proposed designs and open choices. The [roadmap](ROADMAP.md) contains current priorities. Lean implementation outside an approved commission, new pins and CI scope changes require researcher approval.

[Worked imports](lean/README.md#use-the-algebra-results) · [Statement index](lean/statements/README.md) · [Historical module migration](docs/research/issue-210/README.md)
