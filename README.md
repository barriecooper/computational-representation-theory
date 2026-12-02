# Computational representation theory

How do computational presentations compose and extend? How does the cost of representing a function depend on its domain? This research repository studies both questions through algebraic and analytic examples, using quantitative transformations and deformation to compare presentations.

| Start with | Follow the evidence |
| --- | --- |
| [Presentations and gluing](docs/presentations-and-gluing.md) and [sections and extension](docs/folding-and-sections.md) | [Lean statements for gluing](lean/README.md#concrete-pushouts-and-assignment-gluing) and [unfolding](lean/README.md#incidence-unfolding-and-assignment-descent) |
| [Local and global cost](docs/quantitative-composition.md) and [principal EML power domains](docs/principal-power-domains.md) | [Sharp radius](lean/README.md#principal-eml-periodicity-and-the-sharp-radius), [logarithmic bounds and their hypotheses](lean/README.md#logarithmic-disk-power-bounds) |
| [Regular lifts](docs/regular-implicit-differential-presentations.md), [reciprocal coarsenings](docs/reciprocal-coarsening-bounds.md) and [singular limits](docs/singular-limits-and-observables.md) | [Polynomial and block lifts](lean/README.md#algebraic-polynomial-lifts), [based contractions](lean/README.md#based-presentation-contractions), [checked specialization controls](docs/specialization-certification.md) |

- [Roadmap](ROADMAP.md) gives the four-strand retrospective and the dependency order for proposed formalisation. The [programme](docs/programme.md) preserves the mathematical questions and decisions.
- [Evidence index](docs/evidence.md) records checked statements, external premises, review and acceptance. The [Lean statement index](lean/README.md) links to declarations and [pinned reproduction instructions](lean/README.md#reproduce-the-verification).
- [Examples](docs/examples.md) and [thematic reading paths](docs/paper-outlines.md) offer other routes through the theory. The [research notebook for 1 December](docs/notebook/2026-12-01.md) and [2 December](docs/notebook/2026-12-02.md) records dated work and decisions.
- [Architecture](ARCHITECTURE.md), [methodology](METHODOLOGY.md) and the [walkthrough](docs/walkthrough.md) describe how to contribute. The [release readiness inventory](docs/release-readiness.md) records the decisions and checks needed before public access.
