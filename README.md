# Computational representation theory

The same function can have computations with different costs, different internal witnesses and different ways to extend. Computational representation theory asks what the output forgets and what a transformation must preserve. Those questions connect shared circuits to local complex logarithms, algebraic obstructions and the information a machine has to produce.

**Start with [One function, many ways to compute it](docs/mathematics/introduction.md).** The introduction builds the ideas from elementary examples and takes about 10–20 minutes to read. Use the [at-a-glance reference](docs/mathematics/overview.md) or the [worked guide](docs/mathematics/README.md) when looking for a particular result.

## Start with a shared square

Two stored multiplications, $u=x\cdot x$ and $v=u\cdot u$, give $v=x^4$. Unfolding the circuit into an expression uses three multiplications. At input $2$ both give $16$. The [worked example](docs/mathematics/README.md#sharing-compatibility-and-extension) shows how the shared wire governs both gluing and cost.

## Use and verify the library

Import `CRT` for the full Lean library. The [Lean quick start](lean/README.md) gives pinned verification commands and narrow imports. The [architecture](ARCHITECTURE.md) explains how those imports fit together.

The [documentation guide](docs/README.md) links the mathematics, evidence and contribution records. The [roadmap](ROADMAP.md) tracks current priorities. Some historical research records require repository access.

## Licence and citation

[Apache-2.0](LICENSE) covers material the project is entitled to license under those terms. See the [source-provenance guide](docs/contributing/source-provenance.md) and [NOTICE](NOTICE) for adapted and historical material. When citing this AI-assisted research, give the exact release tag or commit and use the project’s [citation metadata](CITATION.cff).
