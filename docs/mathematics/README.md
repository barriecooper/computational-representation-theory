# Mathematics

A presentation records wires and constraints. Its *assignments* solve the constraints, and its *observable* is what the selected output reports. Two presentations can compute the same function with different internal witnesses or costs. The [shared square](../../README.md#start-with-a-shared-square) illustrates this distinction before the topics specialize it.

| Topic | Start here to see |
| --- | --- |
| [Incidence, gluing and extension](incidence/README.md) | How compatible assignments glue and why the logarithm has local lifts that fail to glue globally. |
| [Domain-dependent circuit complexity](eml/README.md) | How the allowed gates and input domain change the least cost of a power circuit. |
| [Quantitative transformations](transformations/README.md) | How reciprocal coordinates make implicit differentiation polynomial and when a witness survives specialization. |
| [Boolean circuits and satisfiability](boolean-sat/README.md) | How circuit equations translate to clauses and how shared variable assignments govern the join. |
| [Observers and bounded machines](execution/README.md) | How a single execution supports traces, counters and erasure, including a bounded Turing machine pilot. |

Each folder starts with an example and links to Lean statements and supporting notes, with the scope of mixed prose and checked results described locally. [Documentation guide](../README.md) · [Open research and notebooks](../research/README.md)
