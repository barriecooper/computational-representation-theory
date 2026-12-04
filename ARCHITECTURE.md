# Architecture

Finite typed syntax and its ordered incidence ports are distinct from assignments, sections and observable functions. Keep internal witnesses available for gluing and transport, and retain the syntax for stored-cost and witness-class comparisons. [Incidence statements](lean/statements/incidence.md)

The Lean package exposes the aggregate [`Incidence` import](lean/Incidence.lean). The narrower entry points below are existing modules and carry their ordinary transitive dependencies. [Pinned verification and full statement reference](lean/README.md)

| Use | Import |
| --- | --- |
| Assignment gluing and boundaries | `Incidence.Pushout`, `Incidence.Sections`, `Incidence.HolomorphicSections` |
| Ranked analytic witnesses and cost | `Incidence.PrincipalEML`, `Incidence.PrincipalEMLLogDiskPower`, `Incidence.MulExpLog` |
| Polynomial lifts and specialization | `Incidence.PolynomialLift`, `Incidence.PartitionWitness`, `Incidence.Specialization` |
| Circuit equations and SAT | `Incidence.BooleanCircuit`, `Incidence.BoundedSAT`, `Incidence.SATSummary` |
| Observer laws, specialization and machine pilot | `Incidence.EventExecution`, `Incidence.EventScan`, `Incidence.EventErasure`, `Incidence.EventErasureCost`, `Incidence.BoundedTM0` |

For executable presentations, define semantic events in the authoritative implementation and derive specialized runners from observer support where the checked staging interfaces apply. Distinguish fuelled transition runs from structural scans. Keep declared tariffs, native measurements and bit-complexity claims separate. [Observer laws](docs/mathematics/execution/event-observer-laws.md)

Native bounded Post belongs to the ordinary Incidence library. Its ordered net and block interfaces retain the graph and its named outputs, and its controls and private declarations participate in the standard build and transitive audit. Frontier remains an independently certified historical comparison in Git. [Native Post](docs/mathematics/execution/native-post/README.md) · [Frontier archive and validation](docs/research/machine-foundation-validation.md)

The [programme](docs/research/programme.md) contains proposed designs and open choices. The [roadmap](ROADMAP.md) contains current priorities. Lean implementation outside an approved commission, new pins and CI scope changes require researcher approval.
