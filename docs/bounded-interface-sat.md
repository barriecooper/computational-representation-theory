# Bounded-interface SAT and semantic summaries

[Issue #117](https://github.com/barriecooper/computational-representation-theory/issues/117) uses the finite CNF semantics of the pinned `Std.Sat.CNF`. A tree node stores a list of variable indices in `Fin n` and the list of clause occurrences it owns. A fork has two children. An empty leaf pads a unary node. This adds a node and an edge and preserves width, local clauses and satisfiability. Bags can be empty and must have distinct indices. The maximum bag cardinality is the width `k`. Indices unused in the formula have no constraints. An empty clause is false, the empty CNF is true, and repeated literals or clause occurrences retain their ordinary semantics.

The tree is a supplied decomposition. Its owned lists concatenate to the canonical input formula. For a separately supplied formula, `Covers` requires both directions of clause membership, which suffices for semantic correctness. To measure literal counts for an external encoding, use an ownership partition of its occurrences, or count the stored occurrences in the tree directly. The executable validator checks bag distinctness, local ownership and the running-intersection conditions. It takes a tree of already range-checked indices. Parsing, comparing externally supplied occurrence lists and finding a decomposition are separate operations.

At a fork, each variable in the parent bag and a child subtree must occur in that child's root bag. Each variable appearing in both child subtrees must occur in the parent bag. These conditions are the recursive form of connected occurrence bags. A path from the parent to a child occurrence passes through the child's root. A path between child subtrees passes through the parent and both child roots. Paths within one child are handled recursively. Conversely, connectivity forces the listed inclusions on each of these paths.

## Recurrence and execution

The relation at a node consists of bag assignments with some extension satisfying the owned clauses in its subtree. The extension is stated using total assignments on the instance variables. The only coordinates that affect the relation are those in the bag. A parent row must satisfy its local clauses and match an extendible row from each child on the corresponding intersection. For the forward direction, restrict a satisfying assignment. For the reverse direction, use the parent row on its bag, then the left witness on the remaining left-subtree variables, then the right witness. The edge conditions guarantee agreement everywhere that these choices overlap. Clause ownership allows the proof to transfer each local clause result using `CNF.Clause.eval_congr`.

`extends_fork_pullback` identifies the two child witnesses with a state of the existing `BoundarySpan.pullback` over the parent row's two restrictions. It uses boundary restrictions on satisfying rows. The parent local condition is imposed separately. This is a checked link at the boundary-span level.

`table` computes the child tables before filtering the parent candidates. For each bag variable, `rowVectors` branches on its two bits. With a distinct bag, two branches that first differ at a variable retain different bits there. Variables outside the bag are stored as false in candidates. The algorithm never branches on them. Each candidate uses a vector indexed by absolute instance positions. The intersection scan precomputes the shared positions as a list of indices from the parent bag. Compatibility follows that list and reads the corresponding bits in the two vectors. The root decision checks whether the final list is nonempty. `mem_table` proves soundness and completeness for the generated candidates and `decideSAT_correct` connects root nonemptiness to satisfiability. The controls exercise an odd inequality cycle, satisfiable overlapping clauses, an empty interface, an empty formula and an empty clause. The one-bag Tseitin adapter composes the root theorem with PR #115's equisatisfiability theorem. The benchmark covers satisfiable and unsatisfiable Tseitin instances.

## Counted operations and representation overhead

Let `B` be the number of tree nodes and `L` the total literal occurrences in the owned clauses. The proof of `work_bounds` charges the operands of the loops, including suffixes skipped by short-circuiting. Each bag generates exactly `2^|bag|` candidates. Each candidate can inspect all local literals. For each edge and each parent row, a join can inspect the entire accepted child table. Each operand pair can compare at most the number of positions in that intersection. The four bounds are

| Operation | Upper bound |
| --- | ---: |
| Candidate rows generated | `B * 2^k` |
| Local predicate literal inspections | `L * 2^k` |
| Compatibility pair tests | `(B - 1) * 4^k` |
| Shared-bit comparisons | `k * (B - 1) * 4^k` |

`countedTable` also records the operations actually visited by short-circuiting, including clause checks and empty clause checks. `countedTable_rows` proves it returns the same ordered rows as the solver. Each node can run all its local clause checks once per row, including at most one empty-clause check per encountered empty clause. `Std.Sat.CNF.Clause.eval` materializes the literal-list view as separate work before running its predicate. This can traverse literals skipped by the predicate and is bounded by the total local literal count per candidate. Each position comparison has two vector reads. The count leaves list traversal, indexing and allocation separate. The nested list membership scans to compute shared positions cost at most `k²` index comparisons per edge. The validator materializes subtree bags and checks membership by list scans. Its repeated traversal and copying are polynomial in the explicit input size. Index comparison and vector access costs depend on their representation.

A vector has `n` Boolean slots. Generation initializes an all-false vector and schedules at most `2^(|bag|+1) - 2` vector updates per node. Each update can incur a vector copy. A conservative allocation allowance is `O(n B 2^k)` slots plus list cells, clauses, intersections and traversal stacks. A compact declared variable range matters. An input format with a binary bound naming very many unused indices needs an assumption on `n`, or polynomial-time renumbering of active variables, for this dense implementation's polynomial-time consequence. For explicit encodings with polynomially bounded `n` and other representation overhead, logarithmic width gives polynomial candidate, clause and join bounds. These counts distinguish abstract operations from bit time.

## Restricted lower bounds

For every Boolean relation on `k` boundary bits, `compile` excludes each forbidden assignment with one clause. Its literals have opposite polarity to the forbidden bits. This includes the two relations on zero bits, represented by the empty formula and by an empty clause. A singleton pinning context adds a unit clause for each coordinate, so its composed satisfiability reads one entry of the relation. If a fixed decoder answers all pinning queries from the summary and the queried row, distinct relations require distinct summaries. Lean checks the cardinality `2^(2^k)` and the conclusion `b ≥ 2^k` for a fixed-length `b`-bit summary. The CNF for an arbitrary relation can itself be exponential.

Equality between two `k`-bit blocks has a compact CNF of exactly `2k` binary clauses. An accepting rectangle containing two distinct diagonal points also contains the corresponding off-diagonal point. Each rectangle can therefore cover at most one of the `2^k` diagonal points. The checked cardinal bound is on the number of accepting rectangles. The logarithm of the number of rectangles is the certificate length for selecting a rectangle from an indexed cover, with each side checking membership. Deterministic communication and unrestricted circuit size are separate models. These examples leave open other algorithms, alternative encodings and decompositions that do not materialize these fixed-cut tables.

## Relation to the transformation programme

A polynomial-time SAT-preserving transformation to a polynomial-size CNF with a supplied logarithmic-width decomposition, polynomially bounded explicit representation and a polynomial-time implementation of the solver would put SAT in P. Standard SAT completeness would then imply P = NP. That completeness step is outside this certification. The premise requires an effective transformation and a supplied decomposition. Small summaries or compact representations alone do not furnish either. The lower bounds concern the specified summaries and fixed cuts.

PR #115's rank-bucket scheduler scans the stored rows once per bucket. `rankBound` can include arbitrary gaps and is independent of the stored gate count. A future machine or uniformity commission must account for its encoding, normalize the ranks, or certify a different scheduler before making a polynomial-time claim.

## Benchmark

Build and run the compiled benchmark from `lean/`.

```sh
lake build satbench
.lake/build/bin/satbench > ../docs/bounded-interface-sat-benchmark.csv
```

The harness is deterministic. Every case performs two warmups and seven recorded trials, with checks against the expected answer and a brute-force baseline when the number of bag variables in the union is at most twelve. There are separate validation, uninstrumented solver and phase passes. The phase pass times intersection preprocessing, row generation, local filtering, joins and root nonemptiness. It materializes a separate local-filter list, so the phase times include timer and instrumentation costs and need not sum to the solver total. The exact operation counters come from a separate observer pass. `largest_table` counts one accepted table. `peak_retained_bound` bounds concurrently retained accepted rows in the schedule that holds both child results during the join. Candidate rows and temporary allocation are additional. `observed_clock_step_ns` records the minimum positive difference across 128 consecutive monotonic-clock pairs per case. It measures observable call granularity on that run. All timing columns use nanoseconds.

The [raw CSV](bounded-interface-sat-benchmark.csv) records 105 trials on 3 December 2026. The machine was a KVM Linux 6.18.64 x86-64 VM on AMD EPYC 9V74, with a two-CPU quota and an 8 GiB memory limit. The pinned Lean 4.36.0 release compiler used its bundled Clang 23.1.1 for native code. The observed clock step was 20–20 ns. The native executable completed in 0.394 s of wall time, including warmups, observer runs and I/O. The focused proof build took 2.348 s, the full build took 5.555 s, the standalone audit took 3.144 s and the incremental executable build took 2.616 s. These are warm-cache runs. Development time was not tracked separately by milestone.

| Case | Answer | Nodes | Width | Solver median, µs | Solver min–max, µs | Pair tests |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `nodes_small` | SAT | 7 | 5 | 31.937 | 31.697–32.658 | 456 |
| `nodes_medium` | SAT | 31 | 5 | 171.375 | 170.994–215.580 | 2280 |
| `nodes_large` | SAT | 127 | 5 | 1155.578 | 1109.259–1543.154 | 9576 |
| `width_small` | SAT | 15 | 3 | 10.596 | 10.496–72.177 | 98 |
| `width_medium` | SAT | 15 | 6 | 199.817 | 199.106–216.973 | 3920 |
| `width_large` | SAT | 15 | 9 | 8725.802 | 7913.243–11066.361 | 232064 |
| `sparse_overlap` | SAT | 15 | 6 | 73.950 | 72.958–102.913 | 448 |
| `dense_unsat` | UNSAT | 15 | 6 | 70.224 | 68.832–85.627 | 0 |
| `parity_sat` | SAT | 3 | 3 | 2.544 | 2.433–3.055 | 9 |
| `parity_unsat` | UNSAT | 3 | 3 | 2.784 | 2.724–2.854 | 4 |
| `empty_formula` | SAT | 1 | 0 | 0.070 | 0.070–0.080 | 0 |
| `empty_clause` | UNSAT | 1 | 0 | 0.091 | 0.080–0.100 | 0 |
| `tseitin_sat` | SAT | 1 | 5 | 7.201 | 7.091–7.351 | 0 |
| `tseitin_unsat` | UNSAT | 1 | 4 | 3.626 | 3.535–6.820 | 0 |
| `equality` | SAT | 1 | 8 | 64.496 | 63.695–252.245 | 0 |

At fixed width five, the three dense SAT cases grow in both nodes and total solver time. At fixed node count fifteen, increasing width increases candidate counts and pair tests. The sparse overlap and dense UNSAT cases use the same width as the dense SAT middle case but visit fewer pairs. These observations depend on the input and short-circuit order. The brute-force pass was skipped only for the sparse case because its variable union exceeded twelve. All timed decisions, observer outputs and eligible brute-force decisions agreed. The recorded matrix had no timeout or memory failure.
