# Computational representation theory

Two computations can give the same answer and still differ in cost, in what they remember and in how easily they can be changed. This project studies those differences through mathematical examples and proofs checked in Lean.

<a name="start-with-a-shared-square"></a>
## Why share a square?

To compute $x^4$, a recipe that evaluates both copies of $(x\cdot x)$ separately and multiplies the results uses three multiplications. Store $u=x\cdot x$ once and compute $u\cdot u$ instead. Now there are two.

Both recipes give $16$ at $x=2$. Looking at the answer alone hides the saving. Here we count multiplication steps. The time taken to multiply large numbers and the memory needed to store them are separate questions.

## How we publish

**This public repository is the publication.** We are experimenting with a way to publish mathematics as it develops. Readers can follow a question from its first formulation through failed approaches and revisions to a precise statement, a proof and the evidence for it. The project has no plans to turn these results into traditional research papers.

The repository also serves as a transparent case study of human–AI research. For example, compare the [question about simultaneous lifting](https://github.com/barriecooper/computational-representation-theory/issues/320), the [implementation and its review](https://github.com/barriecooper/computational-representation-theory/pull/321), and the [mathematical account](docs/mathematics/incidence/common-sections.md). The discussion shows what was predicted, what was checked and which conclusions the researcher accepted. A conjecture, an argument in prose and a theorem checked in Lean carry different kinds of evidence.

You can question a claim in an issue, propose a correction or build on a particular revision. Cite a tag or commit so that others can inspect the same result. [Publication decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7789055401)

## Explore the mathematics

- [One function, many ways to compute it](docs/mathematics/introduction.md) follows a few examples from sharing work to changing a computation.
- [Mathematics at a glance](docs/mathematics/overview.md) introduces the main questions and results.
- [Find a topic](docs/mathematics/README.md) for worked calculations and proofs, or [look up a term](docs/mathematics/terminology.md).

## Use and verify the library

[Build the Lean library and run an example](lean/README.md), [find a theorem](lean/statements/README.md) or [choose an import](ARCHITECTURE.md).

## Research and contributions

Browse [open questions](docs/research/README.md), [verification evidence](docs/evidence/README.md) and [ways to contribute](docs/contributing/README.md). The [documentation guide](docs/README.md) distinguishes checked results from proposals.

## Licence and citation

[Apache-2.0](LICENSE) covers material the project is entitled to license under those terms. See the [source-provenance guide](docs/contributing/source-provenance.md) and [NOTICE](NOTICE) for adapted and historical material. When citing this AI-assisted research, give the exact release tag or commit and use the project’s [citation metadata](CITATION.cff).
