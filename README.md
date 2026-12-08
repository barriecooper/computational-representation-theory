# Computational representation theory

How do finite presentations with shared subexpressions determine the functions we can observe? When can local witnesses be glued, and what does it cost to turn one presentation into another? This project studies those questions through typed incidence diagrams, analytic circuits, Boolean computation and bounded machine execution.

The research follows both computational presentations and observable functions. A presentation determines an observable through its witnesses. Conversely, a fixed observable can admit different presentations, costs and extension domains. Algebraic examples follow polynomial readouts through changes of coordinates and exceptional fibres. Analytic examples follow holomorphic branches and circuits through changes of domain.

Classical representation theory supplies tools for the presentation side: linearized register quivers, path-algebra actions and projective column complexes. These constructions retain different information. Their invariants constrain a source equivalence only when that equivalence preserves the construction. [Deformation, representations and homology](docs/mathematics/incidence/README.md#coefficient-deformation-and-quiver-representations)

## Start with a shared square

To compute $x^4$, introduce two wires $u,v$ and impose $u=x\cdot x$ and $v=u\cdot u$. The graph records two multiplication occurrences. Each has two ordered input ports, even when both ports point to the same wire. An assignment gives values to the wires and witnesses that the constraints hold. For input $2$, the wire values are $(2,4,16)$ and the two multiplication equations supply the witnesses. Reading just $v$ gives the observable $16$. Eliminating the internal wire gives the same input–output function, while an expression tree that writes $(x\cdot x)\cdot(x\cdot x)$ without sharing uses three multiplication occurrences instead of two.

The same questions recur across the project. Can assignments be glued where graphs meet? Can different local computations produce one function even when a cheap global computation is impossible? Can a change of coordinates or a translation preserve the observable with a predictable cost? Can we compute by agreeing only on shared Boolean variables, or run the same machine with different records of its activity?

## Read the mathematics

- [Gluing and extension](docs/mathematics/incidence/README.md) covers assignment gluing, folding and morphisms, and maximal extensions of specified witnesses. Its algebraic examples connect projective charts and graded transport to coefficient deformation, quivers and homology.
- [Domain-dependent circuit complexity](docs/mathematics/eml/README.md) includes the exact two-gate local and three-gate global costs for $x^8$ on the punctured plane. It compares separate multiplication, exponential and logarithm gates with the single exp-minus-log gate $E(x,y)=\exp(x)-\mathop{\mathrm{Log}}y$. Here $\mathop{\mathrm{Log}}$ is the principal branch off the nonpositive real axis.
- [Quantitative transformations](docs/mathematics/transformations/README.md) checks a $4n$ reciprocal reconstruction charge and shows how specialization can destroy a witness while preserving its observable.
- [Boolean circuits and satisfiability](docs/mathematics/boolean-sat/README.md) checks the join algorithm and work counts for supplied decompositions and proves a rectangle lower bound for equality at a specified cut.
- [Observers and bounded machines](docs/mathematics/execution/README.md) checks when an execution can skip constructing event data and connects charged machine steps to a legal bounded trace.

[Lean statements and pinned verification](lean/README.md) gives the source modules and reproduction commands. Import `Incidence` for the full library or the named modules for a narrower entry point. The [architecture](ARCHITECTURE.md) explains how those entry points fit together.

The [roadmap](ROADMAP.md) records current priorities, the [research area](docs/research/README.md) holds open research questions, and the [evidence record](docs/evidence/README.md) links results, reviews and prior work. Some research records require repository access.

See the [documentation guide](docs/README.md) for the reading, Lean and research records, and the [contribution area](docs/contributing/README.md) for corrections, examples and independent use. [Release design and access decisions](docs/contributing/release-readiness.md) describes the proposed public research and reuse model.

## Licence and citation

[Apache-2.0](LICENSE) covers material the project is entitled to license under those terms. See the [source-provenance guide](docs/contributing/source-provenance.md) and [NOTICE](NOTICE) for adapted and historical material. When citing this AI-assisted research, give the exact release tag or commit and use the project’s [citation metadata](CITATION.cff).
