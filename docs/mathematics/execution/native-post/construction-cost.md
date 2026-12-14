# End-to-end construction cost

How much work does the construction require, including on invalid inputs? The bound covers every finite input bit list. The observed worker returns the exact result of the accepted reduction, and its total charge is bounded by `constructionBudget L` for request length `L`. For a valid request, `construct_valid` recovers the accepted SAT equivalence with bounded legal acceptance. For a rejected request the worker returns the parser charge and zero charges for the three subsequent stages. [Composition and theorems](../../../../lean/CRT/Machines/NativePost/ConstructionCost.lean) · [Accepted encoding and reduction](encoded-requests.md) · [Issue #151](https://github.com/barriecooper/computational-representation-theory/issues/151)

## Word and record model

The parser visits gamma and unary fields with a sized cursor. Its bind retains charges incurred before failure. It accounts for the gamma value calculation, table-size guard, destination field scans, word and row copies into arrays, canonical re-encoding, and comparison up to the first mismatch or end. Known finite traversals may pay their extent up front. The table-size guard precedes traversal of the table, so even a large decoded state count with a short suffix fits the quadratic `decodeBudget L`. The result erasure is an equality with `Request.decode` on every bit list. [Parser](../../../../lean/CRT/Machines/NativePost/ParseCost.lean)

The graph worker reuses the accepted finite expressions and layer schedule. It prepays finite preparation, including structural passes for initialization and update. The decoder preparation charge `1000 * (q+w+2)^2` covers three width-`w` scans, construction of the selector expressions over `3(q+1)` situations, and the repeated situation tests and table lookups for the `q+11` signals. The lowerer then charges expression lowering, reference resolution through preceding batch outputs, array append with the preceding row count as copy allowance, and batch-output materialization including predecessor traversal. Its whole dependent batch agrees with the accepted builder. The graph bound uses the existing expression-row and vertex bounds and counts the scheduled steps at the given fuel. [Lowerer](../../../../lean/CRT/Machines/NativePost/Net.lean) · [Graph worker and bounds](../../../../lean/CRT/Machines/NativePost/GraphCost.lean)

The composition feeds the observed graph to the accepted clause and bit workers with their word/record charges. The bit writer charges the suffix-first trace of its right fold. The envelope substitutes input-length bounds for states, word length and unary fuel. A Natural arithmetic operation, index operation, or access to an already materialized array is priced in the stated source model. The instrumentation's own bookkeeping is outside that tariff. The bounds concern the executable charge definitions. A separate operational simulation would also need to justify the prepaid preparation formulas and the assumed costs of base resolvers and expression indexing. [Clause worker](../../../../lean/CRT/Machines/NativePost/CNFCost.lean) · [Bit writer](../../../../lean/CRT/Machines/NativePost/WriteCost.lean) · [Input-length envelopes](../../../../lean/CRT/Machines/NativePost/ChargedReduction.lean)

The bounded source-tariff milestone is complete and Issue #151 is paused. A sequential bit-machine theorem still needs explicit representations and a simulation with charges for arithmetic, indexing, storage, and serialization. Effective symbolic uniformity also needs charged serialization of the wordless circuit and an explicit computable fuel schedule. The worker equality here concerns the encoded reduction. Machine-event and packet correspondence and selective observer erasure remain separate obligations. [Observer laws](../event-observer-laws.md)

## Executable controls

The controls check the full output against the accepted reduction, the combined polynomial envelope, and the three zero charges after a parse failure. The phase values below are source-model charges. [Control module](../../../../lean/CRT/Controls/Machines/NativePost/Construction.lean)

| Control | Request bits | Output bits | Parser | Graph | Clauses | Writer |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Immediate accept | 6 | 1,027 | 294 | 10,851 | 274 | 2,874 |
| Revisit, true or false, fuel 7 | 108 | 350,567 | 48,130 | 13,294,923 | 38,233 | 1,018,404 |
| Revisit, true, fuel 6 | 107 | 271,289 | 47,688 | 8,756,951 | 29,677 | 788,064 |
| Unsupported version | 1 | — | 1 | 0 | 0 | 0 |
| Trailing data | 7 | — | 69 | 0 | 0 | 0 |
| Gamma count of 2⁶⁴ with short suffix | 130 | — | 717 | 0 | 0 | 0 |
| Unterminated gamma | 128 | — | 256 | 0 | 0 | 0 |

For example, the 130-bit malformed gamma case charges 717 units. The worker visits the gamma prefix and pays its prescribed extent allowances before the table-size guard fails. It visits no table entries. In a valid fuel-7 revisit case, the graph phase contributes 13,294,923 of the 14,399,690 source units, including prepaid decoder preparation and visited lowering steps. That breakdown measures the tariff.

## Reproduction

The [pinned library build and audit](../../../../lean/README.md#reproduce-the-verification) now compile all 20 modules and run the controls. The figures below are from the isolated replay before library integration.

### Historical isolated replay

The exact baseline was the merge of PR #152 at `8e7983cac08285f64b8f899cd4328e13776a0078`. The retained producer `54ebe6fd8f3bcb540ffac3179e7d522a87bc10c6` had identical `lean/` and workflow trees. All nine package checkouts were clean and matched the manifest. The SHA-256 of `Incidence.BoundedTM0.olean` was `0eef3e6410cc15d4ef816b16896522aa47cfa26926988349a1c2d726d1127007`. Lean 4.36.0 and Lake 5.0.0-src+611c117 were used with zero dependency compilation, acquisition or Frontier rebuild.

The pinned `lake --no-build build` found all 6,119 jobs current in 2.733 s. The strict `lake env lean -DwarningAsError=true Audit.lean` checked 5,111 declarations in 5.037 s. All 20 isolated modules passed `lean -DwarningAsError=true -o` in 91.536 s of summed wall time. Their 61 transitive reports used only permitted axioms and the replay had zero warnings. A graph proof initially needed a higher heartbeat limit. Preventing local unfolding of the batch implementation let the final replay use the default limit and check the graph module in 3.297 s. Free space was 7,363,260 KiB before replay and 7,351,624 KiB afterwards. At the isolated checkpoint the experiment fell outside the Lean CI path filter.

The host intervals for observed construction and output length were 5.223 ms for immediate accept and 570.542, 543.732 and 414.703 ms for the three revisit samples, in execution order. These intervals precede the separate output equality and charge checks. They are measurements of the Lean execution.
