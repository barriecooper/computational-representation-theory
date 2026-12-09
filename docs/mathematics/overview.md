# Mathematics at a glance

Use this reference to compare reusable theory with selected checked results. The [mathematical introduction](introduction.md) explains the motivation and basic objects. The [terminology index](terminology.md) distinguishes uses across models.

| Topic | Reusable theory | Selected checked results |
| --- | --- | --- |
| Gluing and cost | Typed assignments, pushouts, sections and witness budgets. | Compatible assignments glue, and one interface map injective on wires and occurrences gives the exact charge. Holomorphic lifts glue when they agree on overlaps. [Gluing and extension](README.md#sharing-compatibility-and-extension) |
| Analytic circuits | Ranked gates, holomorphic witnesses and intrinsic cost on a specified domain. | In ranked multiplication–exponential–logarithm (MEL) circuits, $z^8$ costs two gates locally and three on the whole punctured plane. [Exact MEL result](eml/README.md#two-local-gates-and-three-global-gates-for-x8) · [Verification](../evidence/README.md#connected-intrinsic-circuit-gap) |
| Coefficient deformation | First-order variation of operands and readouts, with transport along fixed affine substitution. | Two minimum-cost presentations of the same output have coefficient differential ranks 13 and 14. [Coefficient comparison](README.md#coefficient-variation-and-homology) |
| Charts and specialization | Graded chart transport, tangent compatibility and obstruction quotients. | For the squared transverse chart the Laurent overlap quotient has one missing coefficient. A reciprocal-required witness fails at zero even though its square readout extends. [Chart and specialization examples](README.md#coordinates-and-specialization) |
| Representation and homology | Projective columns from idempotents over arbitrary rings, character modules and their Hom maps. | Extending the marked Diamond resolution to its exceptional quotient leaves the sink column in degree-two homology. [Column and Diamond examples](README.md#coefficient-variation-and-homology) |
| Boolean interfaces | Ranked circuit equations, Tseitin encoding and a Boolean satisfiability (SAT) solver on supplied valid decompositions. | The solver joins on shared variables. At the equality cut, each accepting rectangle covers at most one diagonal point. [Join and cut](README.md#boolean-interfaces-and-sat) |
| Observation and execution | Staged event semantics, observer factorization and bounded step models. | A compiled observer can skip unused fields. Charged successful machine steps equal legal trace length. [Compare two runs](README.md#observations-and-bounded-machines) |

Use the [mathematical topic directory](README.md) to find worked calculations and exact statements, or the [research programme](../research/programme.md) for open questions.
