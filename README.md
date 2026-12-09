# Computational representation theory

How do finite presentations with shared subexpressions determine the functions we can observe? When can local witnesses be glued, and what does it cost to turn one presentation into another? This project studies these questions through typed incidence diagrams, analytic circuits, representations of quivers, Boolean computation and bounded machine execution.

**Start with the [mathematics at a glance](docs/mathematics/overview.md).** It maps the main ideas, checked results and examples. The [worked mathematical guide](docs/mathematics/README.md) explains the examples and links directly to the supporting statements.

## Start with a shared square

Two stored multiplications, $u=x\cdot x$ and $v=u\cdot u$, give $v=x^4$. Unfolding the circuit into an expression uses three multiplications. At input $2$ both give $16$. The [worked example](docs/mathematics/README.md#sharing-compatibility-and-extension) shows how the shared wire governs both gluing and cost.

## Use and verify the library

Import `CRT` for the full Lean library. The [Lean quick start](lean/README.md) gives pinned verification commands and narrow imports. The [architecture](ARCHITECTURE.md) explains how those imports fit together.

The [documentation guide](docs/README.md) links the mathematics, evidence and contribution records. The [roadmap](ROADMAP.md) tracks current priorities. Some historical research records require repository access.

## Licence and citation

[Apache-2.0](LICENSE) covers material the project is entitled to license under those terms. See the [source-provenance guide](docs/contributing/source-provenance.md) and [NOTICE](NOTICE) for adapted and historical material. When citing this AI-assisted research, give the exact release tag or commit and use the project’s [citation metadata](CITATION.cff).
