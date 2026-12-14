# Bounded-interface SAT and semantic summaries

[Topic overview](README.md)

To decide whether all clauses can hold at once, the [solver](https://github.com/barriecooper/computational-representation-theory/issues/117) uses the finite conjunctive normal form (CNF) semantics of the pinned `Std.Sat.CNF`. A tree node stores a list of variable indices in `Fin n` and the list of clause occurrences it owns. A fork has two children. An empty leaf pads a unary node. This adds a node and an edge and preserves width, local clauses and satisfiability. Bags can be empty and must have distinct indices. The maximum bag cardinality is the width `k`. Indices unused in the formula have no constraints. An empty clause is false, the empty CNF is true, and repeated literals or clause occurrences retain their ordinary semantics.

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
| Clause checks | `C * 2^k` |
| Empty clause checks | `E * 2^k` |

`countedTable` also records the operations actually visited by short-circuiting, including clause checks and empty clause checks. `countedTable_rows` proves it returns the same ordered rows as the solver. The generic `scan_charge` and `filter_charge` lemmas bound the charges that those loops actually accumulate, including early exits. Tree induction in `countedTable_work` proves equality for generated candidates and bounds actual literal, pair and bit counts by `work`. It also bounds clause and empty-clause checks, with `C` and `E` the stored clause and empty-clause occurrence counts. `countedTable_width` gives all six explicit bounds for the observer and `countedTable_logarithmic_width` gives the finite polynomial form. `Std.Sat.CNF.Clause.eval` materializes the literal-list view as separate work before running its predicate. This can traverse literals skipped by the predicate and is bounded by the total local literal count per candidate. Each position comparison has two vector reads. The count leaves list traversal, indexing and allocation separate. The nested list membership scans to compute shared positions cost at most `k²` index comparisons per edge. The validator materializes subtree bags and checks membership by list scans. Its repeated traversal and copying are polynomial in the explicit input size. Index comparison and vector access costs depend on their representation.

A vector has `n` Boolean slots. Generation initializes an all-false vector and schedules at most `2^(|bag|+1) - 2` vector updates per node. Each update can incur a vector copy. A conservative allocation allowance is `O(n B 2^k)` slots plus list cells, clauses, intersections and traversal stacks. A compact declared variable range matters. An input format with a binary bound naming very many unused indices needs an assumption on `n`, or polynomial-time renumbering of active variables, for this dense implementation's polynomial-time consequence. For explicit encodings with polynomially bounded `n` and other representation overhead, logarithmic width gives polynomial candidate, clause and join bounds. These counts distinguish abstract operations from bit time.

## Restricted lower bounds

For every Boolean relation on `k` boundary bits, `compile` excludes each forbidden assignment with one clause. Its literals have opposite polarity to the forbidden bits. This includes the two relations on zero bits, represented by the empty formula and by an empty clause. A singleton pinning context adds a unit clause for each coordinate, so its composed satisfiability reads one entry of the relation. If a fixed decoder answers all pinning queries from the summary and the queried row, distinct relations require distinct summaries. Lean checks the cardinality `2^(2^k)` and the conclusion `b ≥ 2^k` for a fixed-length `b`-bit summary. The CNF for an arbitrary relation can itself be exponential.

The exhibited CNF for equality between two `k`-bit blocks uses `2k` binary clauses. An accepting rectangle containing two distinct diagonal points also contains the corresponding off-diagonal point. Each rectangle can therefore cover at most one of the `2^k` diagonal points. The checked cardinal bound is on the number of accepting rectangles. The logarithm of the number of rectangles is the certificate length for selecting a rectangle from an indexed cover, with each side checking membership. Deterministic communication and unrestricted circuit size are separate models. These examples leave open other algorithms, alternative encodings and decompositions that do not materialize these fixed-cut tables.

## Relation to the transformation programme

A polynomial-time SAT-preserving transformation to a polynomial-size CNF with a supplied logarithmic-width decomposition, polynomially bounded explicit representation and a polynomial-time implementation of the solver would put SAT in P. Standard SAT completeness would then imply P = NP. That completeness step is outside this certification. The premise requires an effective transformation and a supplied decomposition. Small summaries or compact representations alone do not furnish either. The lower bounds concern the specified summaries and fixed cuts.

PR #115's rank-bucket scheduler scans the stored rows once per bucket. `rankBound` can include arbitrary gaps and is independent of the stored gate count. A future machine or uniformity commission must account for its encoding, normalize the ranks, or certify a different scheduler before making a polynomial-time claim.

## Benchmark

The Issue #117 CSV was produced from `lean/` at commit `1b1c1575e16046ce78baf296bd15a9eb1d0a81f6`. See the [Issue #119 benchmark](../execution/certified-event-observers.md#native-benchmark) for the current harness.

```sh
lake build satbench
.lake/build/bin/satbench > ../docs/mathematics/boolean-sat/bounded-interface-sat-benchmark.csv
```

The harness is deterministic. Every case performs two warmups and seven recorded trials, with checks against the expected answer and a brute-force baseline when the number of bag variables in the union is at most twelve. The harness measures validation alone, the uninstrumented solver alone, and validation followed by the solver in one timed pass. The phase pass is separate. The CSV records both the declared variable range and the number of distinct variables in the bag union. The phase pass times intersection preprocessing, row generation, local filtering, joins and root nonemptiness. It materializes a separate local-filter list, so the phase times include timer and instrumentation costs and need not sum to the solver total. The exact operation counters come from a separate observer pass. `largest_table` counts one accepted table. `peak_retained_bound` bounds concurrently retained accepted rows in the schedule that holds both child results during the join. Candidate rows and temporary allocation are additional. `observed_clock_step_ns` records the minimum positive difference across 128 consecutive monotonic-clock pairs per case. It measures observable call granularity on that run. All timing columns use nanoseconds.

The [revised raw CSV](bounded-interface-sat-benchmark.csv) records 133 trials on 3 December 2026. The machine was a KVM Linux 6.18.64 x86-64 VM on AMD EPYC 9V74, with a two-CPU quota and an 8 GiB memory limit. The pinned Lean 4.36.0 release compiler used bundled Clang 23.1.1. The observed clock step was 20 ns in every case. The executable took 0.627 s of wall time, including warmups, observer runs and I/O. Warm-cache wall times were 3.442 s for the focused proof build, 5.970 s for the full build, 3.429 s for the standalone audit and 5.346 s for the incremental executable build. Development time was not tracked separately by milestone.

| Case | Nodes | Width | Declared / active | Solver median (range), µs | Validation median, µs | Validated solver median, µs | Brute median, µs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nodes_small` | 7 | 5 | 21 / 5 | 29.795 (29.224–30.065) | 3.645 | 33.009 | 2.714 |
| `nodes_medium` | 31 | 5 | 81 / 5 | 166.718 (152.837–333.054) | 92.658 | 261.879 | 5.518 |
| `nodes_large` | 127 | 5 | 321 / 5 | 1232.711 (1105.812–1349.874) | 4097.214 | 5016.489 | 22.083 |
| `compact_nodes_small` | 7 | 5 | 5 / 5 | 28.643 (28.492–36.895) | 3.406 | 31.977 | 2.273 |
| `compact_nodes_medium` | 31 | 5 | 5 / 5 | 109.783 (109.142–125.186) | 91.847 | 202.500 | 3.294 |
| `compact_nodes_large` | 127 | 5 | 5 / 5 | 476.508 (456.758–509.818) | 3926.370 | 4679.979 | 12.539 |
| `sparse_small` | 7 | 3 | 13 / 9 | 4.186 (4.036–4.316) | 1.813 | 5.738 | 31.967 |
| `width_small` | 15 | 3 | 25 / 3 | 10.846 (10.586–11.217) | 7.992 | 18.568 | 1.422 |
| `width_medium` | 15 | 6 | 49 / 6 | 189.200 (187.017–199.045) | 23.665 | 223.712 | 6.960 |
| `width_large` | 15 | 9 | 73 / 9 | 7920.562 (7745.822–8581.143) | 50.154 | 8344.461 | 64.085 |
| `sparse_overlap` | 15 | 6 | 49 / 41 | 72.017 (71.746–72.778) | 22.774 | 94.941 | — |
| `dense_unsat` | 15 | 6 | 49 / 6 | 69.303 (68.873–84.205) | 21.962 | 91.206 | 17.215 |
| `parity_sat` | 3 | 3 | 4 / 3 | 2.494 (2.384–2.634) | 0.590 | 3.025 | 1.132 |
| `parity_unsat` | 3 | 3 | 4 / 3 | 2.774 (2.734–2.854) | 0.681 | 3.345 | 2.113 |
| `empty_formula` | 1 | 0 | 0 / 0 | 0.051 (0.050–0.060) | 0.050 | 0.080 | 0.050 |
| `empty_clause` | 1 | 0 | 0 / 0 | 0.070 (0.060–0.110) | 0.060 | 0.110 | 0.080 |
| `tseitin_sat` | 1 | 5 | 5 / 5 | 7.291 (7.160–7.471) | 0.791 | 8.011 | 3.445 |
| `tseitin_unsat` | 1 | 4 | 4 / 4 | 3.586 (3.555–3.676) | 0.711 | 4.246 | 3.595 |
| `equality` | 1 | 8 | 8 / 8 | 66.528 (66.238–69.843) | 1.052 | 67.861 | 15.473 |

The original dense series increases the declared variable range with height or width even though only one bag's variables are active. This increases the size of the vector allocations alongside the operation counts. The compact width-five controls hold the declared and active counts at five while varying node count. At 127 nodes, the compact case had a median solver time of 0.477 ms versus 1.233 ms in the original dense case. Validation still dominated both. In the original case it took a median of 4.097 ms and the directly timed validated solve took 5.016 ms. In the compact case those medians were 3.926 ms and 4.680 ms. Validation repeatedly traverses subtree bag lists, so reducing vector size alone does little to its cost on these chains.

Brute force was faster on these dense synthetic cases, where it enumerated only the globally active bits, which fit in a single bag. The small sparse chain had width three and nine active variables. Its validated solve was faster than brute force on this machine and input. The larger sparse chain had 41 active variables, so its brute-force pass was skipped under the cap of twelve. These measurements describe the tested cases and the observed short-circuit order. All decisions agreed with their expected answers and eligible brute-force results. There were no timeout or memory failures.
