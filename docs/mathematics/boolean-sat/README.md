# Boolean circuits and bounded-interface SAT

A finite ranked Boolean DAG has a unique full assignment for each input. The Tseitin encoding uses gate constraints and a required output, and existentially projecting auxiliary wires preserves satisfiability. Stored gates and encoding size have separate bounds. The rank-bucket interpreter scans the numeric rank bound, which may be exponential in its binary encoding length. [Equisatisfiability](../../../lean/Incidence/BooleanCircuit.lean#L299) · [Representation and counts](boolean-circuits.md)

For a small satisfiability (SAT) example, split $(a\lor b)\land(\neg b\lor c)$ into its two clauses and share only $b$. With $a=\mathrm{false}$, the left part allows only $b=\mathrm{true}$. With $c=\mathrm{false}$, the right part allows only $b=\mathrm{false}$. Both parts are satisfiable on their own, yet their tables have no common row under those boundary choices. The same join on agreed values is the basic operation in the solver. The decomposition is supplied with the input. Finding one of small width is a separate problem.

## Checked join and work counts

Given a valid tree covering the formula, the solver joins child tables on shared positions, filters by the local clauses and tests whether the root table is nonempty. A surviving row can extend to a satisfying assignment in its subtree. With $B$ bags of size at most $k$, the observed work is bounded by $B2^k$ candidate rows and $(B-1)4^k$ pair checks, including early exit in the actual loop counts. The counted trace records retained rows and a peak retained-row bound for the explicit tables. These are storage statistics in the representation, with dense row storage, allocation and bit-time costs accounted for separately. The supplied valid decomposition is part of the input. [Solver correctness](../../../lean/Incidence/BoundedSAT.lean#L476) · [Observed work bounds](../../../lean/Incidence/BoundedSATObserver.lean#L218) · [Table storage trace](../../../lean/Incidence/BoundedSATTrace.lean#L108) · [Work and representation assumptions](bounded-interface-sat.md#counted-operations-and-representation-overhead)

## A lower bound at a fixed cut

The exhibited CNF for equality of two $k$-bit blocks uses $2k$ binary clauses. An accepting rectangle across the block cut can contain at most one diagonal point. Including two would force an off-diagonal point into the rectangle. Lean checks the resulting lower bound of $2^k$ rectangles for an exact cover at that cut. The statement concerns this representation of equality and leaves other decompositions and unrestricted circuit size open. These results give no P versus NP separation. [Checked rectangle bound](../../../lean/Incidence/SATSummary.lean#L126) · [Restricted lower bounds](bounded-interface-sat.md#restricted-lower-bounds)

## In this folder

[Circuit evaluation and encoding](boolean-circuits.md) · [Decomposition algorithm and counts](bounded-interface-sat.md) · [Checked SAT controls](../../../lean/Incidence/BoundedSATExamples.lean) · [SAT benchmark](bounded-interface-sat-benchmark.csv) · [Observer timings](bounded-sat-observer-benchmark.csv) · [Lean statements](../../../lean/statements/boolean-sat.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)

[Compact affine boundary summaries](affine-boundary-summaries.md) give a constructive comparison with arbitrary boundary relations. [Canonical classification and affine expressivity](affine-summary-classification.md) give the exact graph relation count and the comparison with general affine relations.

[Effective affine rows and hidden witnesses](affine-row-calibration.md) compares the graph, affine and explicit table presentations and checks what projection forgets about extension witnesses.
