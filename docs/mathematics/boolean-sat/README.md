# Boolean circuits and bounded-interface SAT

A finite ranked Boolean DAG has a unique full assignment for each input. The Tseitin encoding uses gate constraints and a required output, and existentially projecting auxiliary wires preserves satisfiability. Stored gates and encoding size have separate bounds. [Equisatisfiability](../../../lean/Incidence/BooleanCircuit.lean#L299) · [Representation and counts](boolean-circuits.md)

For a small satisfiability (SAT) example, split $(a\lor b)\land(\neg b\lor c)$ into its two clauses and share only $b$. With $a=\mathrm{false}$, the left part allows only $b=\mathrm{true}$. With $c=\mathrm{false}$, the right part allows only $b=\mathrm{false}$. Both parts are satisfiable on their own, yet their tables have no common row under those boundary choices. The same join on agreed values is the basic operation in the solver. The decomposition is supplied with the input. Finding one of small width is a separate problem.

Given a valid tree covering the formula, the SAT evaluator enumerates bag rows and joins child tables on shared positions. A surviving row represents a possible extension to the subtree. The verified capacity bounds count concrete operations and depend on interface width. The equality relation gives a compact formula whose representation by rectangles across the prescribed cut can require exponentially many rectangles. These lower bounds concern specified summaries at a fixed interface. [Solver correctness](../../../lean/Incidence/BoundedSAT.lean#L476) · [Model and controls](bounded-interface-sat.md) · [Statements](../../../lean/statements/boolean-sat.md)


## In this folder

[Circuit evaluation and encoding](boolean-circuits.md) · [Decomposition algorithm and counts](bounded-interface-sat.md) · [Checked SAT controls](../../../lean/Incidence/BoundedSATExamples.lean) · [SAT benchmark](bounded-interface-sat-benchmark.csv) · [Observer timings](bounded-sat-observer-benchmark.csv) · [Lean statements](../../../lean/statements/boolean-sat.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
