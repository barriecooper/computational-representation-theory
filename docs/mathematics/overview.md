# Mathematics at a glance

A circuit, a system of equations and a bounded machine run can all be described by data and constraints. A **presentation** records that description. An **assignment** or **witness** satisfies it. A **section** chooses a witness for each input in a domain. A **readout** reports the observable function. The same function can come from presentations with different costs and different domains of extension.

## One computation, three questions

To compute $x^4$, store $u=x\cdot x$ and $v=u\cdot u$. At input $2$, the witness supplies $u=4$ and $v=16$. The two equations glue along their shared value of $u$. The stored circuit uses two multiplications, while the unfolded expression $(x\cdot x)\cdot(x\cdot x)$ uses three. The readout is the same. What changed was the presentation, the interface along which witnesses must agree, and the cost of the chosen representation. [Work through the example](README.md#sharing-compatibility-and-extension)

| Question | What is established |
| --- | --- |
| When can local witnesses be combined? | Assignments on a pushout correspond to compatible pairs, with an exact charge formula under the specified injectivity hypotheses. Holomorphic sections glue when the lifts agree on overlaps. A common readout can survive even when the lifts cannot glue. [Gluing and extension](README.md#sharing-compatibility-and-extension) |
| Can local and global costs differ? | In the ranked multiplication–exponential–logarithm model, $z^8$ costs two gates near every point of the punctured plane and three on the whole punctured plane. [Work out the two constructions](README.md#local-and-global-circuit-cost) |
| What survives a change of presentation? | The same nonzero output can have coefficient differentials of ranks 13 and 14. A powered chart can lose a transverse lift, and extending the marked Diamond resolution across its exceptional quotient leaves degree-two homology. [Compare the witnesses](README.md#coefficient-variation-and-homology) · [Work the chart calculation](README.md#coordinates-and-specialization) |
| What information must cross an interface? | A supplied valid SAT decomposition permits a checked table join. Across the specified equality cut, each accepting rectangle covers at most one diagonal point. [Work the join and the cut](README.md#boolean-interfaces-and-sat) |
| What can a running program skip? | A compiled observer can omit fields when its update factors through what is kept. A bounded machine still follows the same transition semantics, and its successful charged steps equal the legal trace length. [Compare two runs](README.md#observations-and-bounded-machines) |

**Read further.** The [worked mathematical guide](README.md) connects these examples to exact Lean statements and their hypotheses. The [research programme](../research/programme.md) follows both presentations and the functions they compute, including maximal extensions, cycles, categorical and homological structure, and complexity. Those directions extend beyond the claims above.
