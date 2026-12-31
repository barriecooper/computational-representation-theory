# Boolean circuits and bounded-interface SAT

Yuki Obuchi gave the earlier [six-input example](quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit). With free affine operations, five quadratic Boolean outputs cost six shared ANDs unrestricted and seven in one layer. CRT proves both minima for a [different example](quadratic-sharing.md#comparing-the-two-examples). Whether any **pair** saves an AND remains open. [Proof status and replays](../../evidence/README.md#boolean-costs)

[Two cubic columns](quadratic-sharing.md#why-two-cubic-columns-need-nine-ands) See why the same suffix must work on every restriction. Two six-bit columns cost nine ANDs in either model.

[Four cubic columns](quadratic-sharing.md#how-much-does-a-cubic-pencil-cost) Compare the ordered interval 16–18 with exact parallel cost 18.

[Three ANDs per column](quadratic-sharing.md#can-nonlinear-sharing-beat-three-ands-per-column) Choose a fibre through an arbitrary ordered circuit. Count the two polar images to exclude every cheaper realization.

[Why nine ANDs?](quadratic-sharing.md#why-do-three-columns-require-nine-ands) A different twelve-bit pair uses three four-bit columns. An independent slice rules out eight gates even when nonlinear wires cancel at readout.

[Quadratic pairs](quadratic-sharing.md#when-can-a-pair-save-a-product) compares scalar prices, protected substitutions and locally replaceable products.

[Quadratic Boolean sharing](quadratic-sharing.md) studies the AND-only cost with free affine readout, including normalization of unrestricted chronological programs.

Boolean satisfiability (SAT) asks whether all clauses have a common satisfying assignment. The solver assumes a supplied decomposition. Finding one of small width is a separate problem. [Worked join across one shared variable](../introduction.md#from-shared-variables-to-shared-observations)

A finite ranked Boolean directed acyclic graph (DAG) has a unique full assignment for each input. The Tseitin encoding uses gate constraints and a required output, and existentially projecting auxiliary wires preserves satisfiability. Stored gates and encoding size have separate bounds. The rank-bucket interpreter scans the numeric rank bound, which may be exponential in its binary encoding length. [Equisatisfiability](../../../lean/CRT/Boolean/Circuits/Tseitin.lean#L166) · [Representation and counts](boolean-circuits.md)

## Checked join and work counts

Given a valid tree covering the formula, the solver joins child tables on shared positions, filters by the local clauses and tests whether the root table is nonempty. A surviving row can extend to a satisfying assignment in its subtree. With $B$ bags of size at most $k$, the observed work is bounded by $B2^k$ candidate rows and $(B-1)4^k$ pair checks, including early exit in the actual loop counts. The counted trace records retained rows and a peak retained-row bound for the explicit tables. These are storage statistics in the representation, with dense row storage, allocation and bit-time costs accounted for separately. The supplied valid decomposition is part of the input. [Solver correctness](../../../lean/CRT/SAT/Bounded/Core.lean#L476) · [Observed work bounds](../../../lean/CRT/SAT/Bounded/Observers.lean#L218) · [Table storage trace](../../../lean/CRT/SAT/Bounded/Trace.lean#L108) · [Work and representation assumptions](bounded-interface-sat.md#counted-operations-and-representation-overhead)

## A lower bound at a fixed cut

The exhibited formula in conjunctive normal form (CNF) for equality of two $k$-bit blocks uses $2k$ binary clauses. An accepting rectangle across the block cut can contain at most one diagonal point. Including two would force an off-diagonal point into the rectangle. Lean checks the resulting lower bound of $2^k$ rectangles for an exact cover at that cut. The statement concerns this representation of equality and leaves other decompositions and unrestricted circuit size open. These results give no P versus NP separation. [Checked rectangle bound](../../../lean/CRT/SAT/Bounded/Summaries.lean#L122) · [Restricted lower bounds](bounded-interface-sat.md#restricted-lower-bounds)

## In this folder

[Circuit evaluation and encoding](boolean-circuits.md) · [Decomposition algorithm and counts](bounded-interface-sat.md) · [Checked SAT controls](../../../lean/CRT/Controls/SAT/Bounded.lean) · [SAT benchmark](bounded-interface-sat-benchmark.csv) · [Observer timings](bounded-sat-observer-benchmark.csv) · [Lean statements](../../../lean/statements/boolean-sat.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)

[Compact affine boundary summaries](affine-boundary-summaries.md) give a constructive comparison with arbitrary boundary relations. [Canonical classification and affine expressivity](affine-summary-classification.md) give the exact graph relation count and the comparison with general affine relations.

[Effective affine rows and hidden witnesses](affine-row-calibration.md) compares the graph, affine and explicit table presentations and checks what projection forgets about extension witnesses.
