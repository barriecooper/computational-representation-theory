# Computational representation theory

**[What survives a change of computation?](docs/mathematics/milestone.md)** Follow truncated multiplication, paired pencils, lift reflection and joint actions through to overlap repair, feedback and charged execution. [Proposed v0.2.0 and verification](docs/releases/v0.2.0.md)

The same function can have computations with different costs, different saved intermediate values and different ways to extend. Computational representation theory asks what the output forgets and what a change to the computation must preserve. Those questions connect shared circuits to local complex logarithms, algebraic obstructions and the information a machine has to produce.

**Start with [One function, many ways to compute it](docs/mathematics/introduction.md).** The introduction builds the ideas from elementary examples and takes about 10–20 minutes to read. The [overview](docs/mathematics/overview.md) compares models and results. The [mathematical topic directory](docs/mathematics/README.md) finds worked calculations and sources. Use the [terminology index](docs/mathematics/terminology.md) to look up a term.

<a name="start-with-a-shared-square"></a>
Two stored multiplications suffice for $x^4$ when the first square is reused. [Shared-square example](docs/mathematics/introduction.md)

## Use and verify the library

Import `CRT` for the full Lean library. The [Lean quick start](lean/README.md) gives pinned verification commands and narrow imports. The [architecture](ARCHITECTURE.md) explains how those imports fit together.

The [documentation guide](docs/README.md) links the mathematics, evidence and contribution records. The [roadmap](ROADMAP.md) tracks current priorities. Some historical research records require repository access.

## Licence and citation

[Apache-2.0](LICENSE) covers material the project is entitled to license under those terms. See the [source-provenance guide](docs/contributing/source-provenance.md) and [NOTICE](NOTICE) for adapted and historical material. When citing this AI-assisted research, give the exact release tag or commit and use the project’s [citation metadata](CITATION.cff).
