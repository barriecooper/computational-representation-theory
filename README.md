# Computational representation theory

How do finite presentations with shared subexpressions determine the functions we can observe? When can local witnesses be glued, and what does it cost to turn one presentation into another? This project studies those questions through typed incidence diagrams, analytic circuits, Boolean computation and bounded machine execution.

## Start with a shared square

To compute $x^4$, introduce two wires $u,v$ and impose $u=x\cdot x$ and $v=u\cdot u$. The graph records two multiplication occurrences. Each has two ordered input ports, even when both ports point to the same wire. An assignment gives values to the wires and witnesses that the constraints hold. For input $2$, the wire values are $(2,4,16)$ and the two multiplication equations supply the witnesses. Reading just $v$ gives the observable $16$. Eliminating the internal wire gives the same input–output function, while an expression tree that writes $(x\cdot x)\cdot(x\cdot x)$ without sharing uses three multiplication occurrences instead of two.

The same questions recur across the project. Can assignments be glued where graphs meet? Can different local computations produce one function even when a cheap global computation is impossible? Can a change of coordinates or a translation preserve the observable with a predictable cost? Can we compute by agreeing only on shared Boolean variables, or run the same machine with different records of its activity?

## Read the mathematics

- [Gluing and extension](docs/paper-outlines.md#from-presentations-to-observable-extension) follows the shared square and a logarithm that can be chosen locally but cannot be chosen globally.
- [Domain-dependent circuit complexity](docs/paper-outlines.md#domain-dependent-eml-complexity) compares separate multiplication, exponential and logarithm gates with the single exp-minus-log gate $E(x,y)=\exp(x)-\operatorname{Log}y$. Here $\operatorname{Log}$ is the principal branch off the nonpositive real axis.
- [Quantitative transformations](docs/paper-outlines.md#quantitative-observable-preserving-transformations) uses an implicit curve to show how a new coordinate can make differentiation polynomial.
- [Boolean circuits and satisfiability](docs/paper-outlines.md#boolean-circuits-and-bounded-interface-sat) solves a small constraint problem by matching possible values on a shared variable.
- [Observers and bounded machines](docs/paper-outlines.md#certified-observers-and-bounded-machines) explains how one checked execution can count, record or omit events.

[Lean statements and pinned verification](lean/README.md) gives the source modules and reproduction commands. Import `Incidence` for the full library or the named modules for a narrower entry point. The [architecture](ARCHITECTURE.md) explains how those entry points fit together.

The [roadmap](ROADMAP.md) records current priorities, the [programme](docs/programme.md) holds open research questions, and the [evidence record](docs/evidence.md) links results, reviews and prior work. Some research records require repository access.

See the [documentation guide](docs/README.md) for the reading, Lean and research records, and the [contributor guide](docs/walkthrough.md) for corrections, examples and independent use. [Release design and access decisions](docs/release-readiness.md) describes the proposed public research and reuse model.
