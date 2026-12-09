# Mathematics at a glance

A circuit, a system of equations and a bounded machine run can all be described by data and constraints. A **presentation** records that description. An **assignment** or **witness** satisfies it. A **section** chooses a witness for each input in a domain. A **readout** reports the observable function. The same function can come from presentations with different costs and different domains of extension.

## One computation, three questions

To compute $x^4$, store $u=x\cdot x$ and $v=u\cdot u$. At input $2$, the witness supplies $u=4$ and $v=16$. The two equations glue along their shared value of $u$. The stored circuit uses two multiplications, while the unfolded expression $(x\cdot x)\cdot(x\cdot x)$ uses three. The readout is the same. What changed was the presentation, the interface along which witnesses must agree, and the cost of the chosen representation. [Work through the example](README.md#sharing-compatibility-and-extension)

| Topic | Reusable theory | Selected checked results |
| --- | --- | --- |
| Gluing and cost | Typed assignments, pushouts, sections and witness budgets. | Compatible assignments glue, and injectivity on vertices and occurrences gives the exact charge. Holomorphic lifts glue when they agree on overlaps. [Gluing and extension](README.md#sharing-compatibility-and-extension) |
| Analytic circuits | Ranked gates, holomorphic witnesses and intrinsic cost on a specified domain. | In ranked multiplication–exponential–logarithm (MEL) circuits, $z^8$ costs two gates locally and three on the whole punctured plane. [The two constructions](README.md#local-and-global-circuit-cost) · [Verification](../evidence/README.md#connected-intrinsic-circuit-gap) |
| Coefficient deformation | First-order variation of operands and readouts, with transport along fixed affine substitution. | Two minimum-cost presentations of the same output have coefficient differential ranks 13 and 14. [Coefficient comparison](README.md#coefficient-variation-and-homology) |
| Charts and specialization | Graded chart transport, tangent compatibility and obstruction quotients. | For the squared transverse chart the Laurent overlap quotient has one missing coefficient. A reciprocal-required witness fails at zero even though its square readout extends. [Chart and specialization examples](README.md#coordinates-and-specialization) |
| Representation and homology | Projective columns from idempotents over arbitrary rings, character modules and their Hom maps. | Extending the marked Diamond resolution to its exceptional quotient leaves the sink column in degree-two homology. [Column and Diamond examples](README.md#coefficient-variation-and-homology) |
| Boolean interfaces | Ranked circuit equations, Tseitin encoding and a solver on supplied valid decompositions. | The solver joins on shared variables. At the equality cut, each accepting rectangle covers at most one diagonal point. [Join and cut](README.md#boolean-interfaces-and-sat) |
| Observation and execution | Staged event semantics, observer factorization and bounded step models. | A compiled observer can skip unused fields. Charged successful machine steps equal legal trace length. [Compare two runs](README.md#observations-and-bounded-machines) |

**New to the programme?** Start with the [mathematical introduction](introduction.md).

**Read further.** The [worked mathematical guide](README.md) connects these examples to exact Lean statements and their hypotheses. The [research programme](../research/programme.md) follows both presentations and the functions they compute, including maximal extensions, cycles, categorical and homological structure, and complexity. Those directions extend beyond the claims above.
