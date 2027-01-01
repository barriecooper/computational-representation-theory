# Encoded bounded Post requests

The construction checks encoded requests, the actual encoded SAT reduction and operational charges for the clause-construction and serialization stages. It retains the [typed native generator](README.md) and [accepted Frontier reference](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md). The native representation is smaller in the matched examples and uses the local machine semantics directly. [PR #150 review](https://github.com/barriecooper/computational-representation-theory/pull/150#pullrequestreview-6185307986)

## Request grammar and semantics

The version-zero bitstream starts with bit `0`, followed by the existing gamma code for the number of states `q+1`. Exactly `q+1` rows follow in state order. Row tags `00`, `01` and `10` denote accept, reject and active. An active row carries three entries in symbol order, blank, false and true. A zero presence bit represents a missing action. A one presence bit is followed by the destination in the least width that can encode a state index below `q+1`. For a one-state machine that field is empty. Action tags `00`, `01` and `10` denote left, right and write. A write appends a two-bit code for the symbol. The table is followed by unary length and fuel (each a run of ones terminated by zero), then exactly the declared number of word bits. Other tags, out-of-range destination and symbol codes, truncation and trailing bits reject. [Encoder and parser](../../../../lean/CRT/Machines/NativePost/Request.lean)

The decoder carries dimensions and range proofs in the resulting typed request. It checks canonical re-encoding, which adds a full input pass and exposes an exact theorem `decode_spec` for the accepted language. Parsed word bits are stored in an array before fixed units read them. The length theorem charges each concrete row and entry, including the opcode and optional symbol. The actual input length bounds `q+1+n+fuel`; the unary numeric fields matter to that bound. The table, length and fuel determine the executable symbolic circuit, while the actual word fixes the input coordinates. A valid request with a missing action denotes a stuck run and still produces a formula. [Request lengths](../../../../lean/CRT/Machines/NativePost/Request.lean) · [Symbolic projection and encoded reduction](../../../../lean/CRT/Machines/NativePost/Reduction.lean)

`reduce_valid` proves that every valid request produces the accepted native bitstring and that bare-bitstring satisfiability is equivalent to a bounded legal accepting run. `reduce_rejects` characterizes failure using the same canonical grammar. The fixed formula has a unique satisfying valuation in the accepting case. The output framing is the existing self-describing gamma header, width-tagged clauses, signed indices and terminator. The checked writer succeeds exactly on formulas with widths one through three and returns precisely that encoding. The actual output length is bounded by `outputEnvelope`, an explicit polynomial in the request bit length derived from the verified vertex and emission bounds. The circuit stores exactly one input row at each word coordinate and no other input rows. The emitted fixing units are exactly the `n` prefix units in order. For `V` declared vertices the fixed formula consequently has at most `3V+1+n` clauses and `7V+1+n` literal occurrences. [Input prefix and sharper counts](../../../../lean/CRT/Machines/NativePost/InputPrefix.lean) The four cutoff statuses and the ordered evaluation remain those of [PostRun](../../../../lean/CRT/Machines/NativePost/Run.lean). [Reduction theorems](../../../../lean/CRT/Machines/NativePost/Reduction.lean)

## Operational charges

`reduceObserved` parses the request and constructs the accepted graph, then uses two observed workers to produce its clause list and bitstream. The workers use the existing [event observer](../../../../lean/CRT/Execution/Observers/EventObserver.lean). The returned bits are independent of both observers and equal the original encoded reduction. Events occur as the worker performs the operation. An observer can count, keep a trace or ignore the events. The erasure theorem refers to the emitted result and the original reduction. It does not assign a runtime saving to an arbitrary observer. [Observed reduction and bounds](../../../../lean/CRT/Machines/NativePost/ChargedReduction.lean)

| Worker | Operations and storage | Proven charge |
| --- | --- | --- |
| Clause construction | One finite index enumeration, one event per row visit and per actual representative predicate test, one fixed-word read per input row, and a charge for emitting and prefixing each small block of clauses. The worker shares the index list, uses the same representative predicate as the generic emitter and preserves the exact output-unit, row-clause and input-unit order. Each clause has at most three literals along the reduction. | `V*(V+8)+6*V+4` bounds the executable count for `V` declared vertices, including the worst-case representative scans. [CNF worker](../../../../lean/CRT/Machines/NativePost/CNFCost.lean) |
| Serialization | The writer traverses the clause and literal lists, prepares fixed-width words, reads the addressed digits and prepends one output cell per written bit. It works suffix first, so prefixing a bit needs one cons and the writer avoids repeated copying of the accumulated output. Setup charges pay for position lists and the unary header prefix. | For `k=log2(V+1)`, `w=indexWidth V`, `C` clauses and `P` literal occurrences, the counter returns exactly `5k+5+3C+(3w+3)P`. This is at most three times the actual number of output bits. [Bit worker](../../../../lean/CRT/Machines/NativePost/WriteCost.lean) |

The charge model uses word and bounded-record operations. A representative probe pays for the indexed row lookup, tag inspection and finite-coordinate comparison. A clause-block charge pays for visiting and constructing its bounded records and joining the short emitted prefix. A prepared-word digit costs one indexed query plus a separate output write. Operations such as obtaining widths and preparing a BitVec use word primitives, with indices in the declared range and digit positions below the computed width. The model abstracts host allocations and reference-counting beyond the specified list and record operations, the implementation of indexed reads and word arithmetic, and the observer's own bookkeeping. The verified polynomial suffix bounds make no assumption that an arbitrary-precision integer, host array or BitVec query takes constant bit-machine time.

The follow-up supplies charged implementations for the decoder and graph builder and composes the four stages. The earlier suffix-only measurements below describe PR #152. [End-to-end construction cost](construction-cost.md)

## Checks and reproduction

The [control module](../../../../lean/CRT/Controls/Machines/NativePost/Request.lean) executes the requested empty, zero-fuel, two-direction move, write and missing-action cases. It checks the named final status and compares each generated stream bit for bit against the accepted typed emitter. Malformed cases include incomplete header or row, reserved tags, destination and write codes outside their ranges, truncation and extra bits. It also parses the empty control's emitted formula and varies symbolic word length for growth samples.

| Control | Request bits | CNF bits | Clause charge | Writer charge |
| --- | ---: | ---: | ---: | ---: |
| Immediate accept, empty, fuel 0 | 6 | 1,027 | 274 | 2,874 |
| Revisit, true, fuel 7 | 108 | 350,567 | 38,233 | 1,018,404 |
| Revisit, false, fuel 7 | 108 | 350,567 | 38,233 | 1,018,404 |
| Revisit, true, fuel 6 | 107 | 271,289 | 29,677 | 788,064 |
| Missing action, empty, fuel 0 | 99 | 7,048 | 1,180 | 20,158 |
| Three writes | 58 | 66,047 | 8,618 | 190,730 |
| Right edge at cutoff | 17 | 9,857 | 1,662 | 28,192 |
| Immediate accept, length 8 | 22 | 4,535 | 962 | 12,863 |
| Immediate accept, length 32 | 70 | 19,467 | 3,662 | 55,857 |

The bit lengths of the matched cases equal those in the accepted native experiment. Each charge is in its worker's tariff. These are operation counts on actual executions, independent of host wall time. The request growth controls exercise repeated representative scans without changing the decision rule. Frontier comparison remains the historical structural evidence in [the native experiment](README.md#matched-execution-controls).

For current verification, use the [pinned library build and audit](../../../../lean/README.md#reproduce-the-verification). The following measurements describe the earlier isolated replay on PR #152.

The retained producer was `54ebe6fd8f3bcb540ffac3179e7d522a87bc10c6`. Its `lean/` and workflow contents are identical at the #151 baseline. All nine clean package revisions matched the manifest. The SHA-256 of the retained `Incidence.BoundedTM0.olean` was `0eef3e6410cc15d4ef816b16896522aa47cfa26926988349a1c2d726d1127007`. The isolated modules were rebuilt in an empty object directory with warm dependencies. The pinned `lake --no-build build` found 6,119 jobs current in 4.414 s and the strict `Audit.lean` invocation audited 5,111 declarations in 5.293 s.

A redundant dependent circuit-equality assertion exhausted elaboration heartbeats in the fresh replay. The public symbolic constructor uses the table, length and fuel directly. The affected dependency suffix was replayed from that point after removing the redundant assertion. At that revision the experimental path fell outside the Lean workflow filter. See the replay record in [PR #152](https://github.com/barriecooper/computational-representation-theory/pull/152).

All 16 strict checks passed, with 48 allowed-only transitive reports and zero warnings. The small matched request took 4.419 ms in-process for encoded reduction and length measurement. The three revisit samples took 699.192, 674.818 and 717.569 ms in table order. These intervals include the decoding and graph construction of that revision and exclude the subsequent bit equality and status checks.

[Issue #151](https://github.com/barriecooper/computational-representation-theory/issues/151) used baseline `64440743b99a96822479f242d67c7187a5396139`.
