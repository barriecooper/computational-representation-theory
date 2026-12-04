# Native bounded Post circuit experiment

The design uses one-hot state, head and three-symbol cell buses. A layer first scans the symbol under the unique head. It shares the selected action and the decoded status and write/move features across all destination wires. A subsequent layer references the prior state, head and tape outputs in the same ordered graph. A terminal or missing transition preserves the configuration, and final status inspection needs no additional movement. A standalone movement layer requires the commanded neighbor to be inside its finite window. The intended closed window is `[-f, max(0,n-1)+f]`; the reachable-head bound supplies this precondition for the first `f` layers.

An ordered append-only net supplies stable natural wire numbers. Boolean expressions for individual gates and local folds are lowered over references to previously stored features. This keeps initialization, scanning, transition decoding and local updates explicit, and avoids expanding prior layers into trees. The proof interface uses the existing local circuit equations. The executable path uses arrays, finite indices and Boolean operations over typed construction data. The one-hot buses favor direct read, shift and frame proofs and may require more wires than binary encoding.

## What is checked

- [PostNet](PostNet.lean) stores one array of ordered Boolean nodes. Every operand is earlier than its row. Appending rows preserves every old evaluation. `batch_values` relates the actual stored rows back to local expressions. Indexed batch outputs are materialized once, so multiple consumers share wire numbers and previous stages.
- [PostLayer](PostLayer.lean) gives every state, head, cell symbol, movement, write and status bit a named index. `step_refines` checks state change, neighbor shifts, terminal or stuck stutter and cell-level write/frame behavior, provided the resulting head is in the finite window. [`standalone_refines`](PostRun.lean) specializes this to an actual circuit with all configuration coordinates declared as inputs. The same stored graph supports every named output. Its one-output projection satisfies the local circuit equations and inherits the [incidence equivalence](../../lean/Incidence/BooleanCircuit.lean).
- [PostRun](PostRun.lean) initializes from symbolic word wires and appends one step per unit of fuel. A remaining-room invariant justifies all reachable neighbor references. `reached_refines` identifies every named feature with the bounded interpreter. `final_status` observes the reached configuration without moving. Tags are accept, reject, stuck and exhausted, in that order. `output_accepts` gives the bounded legal witness in the existing model.
- [PostCNF](PostCNF.lean) uses the existing Tseitin writer and fixes the input rows to the given word with unit clauses. It proves propositional equivalence and uniqueness over all declared wires. [PostBits](PostBits.lean) uses core `BitVec` for the big-endian fixed-width words. The self-describing format uses a gamma code of the variable count plus one, two-bit clause tags for widths one through three, signed fixed-width indices, and a zero tag with no trailing bits. Its decoder recovers ordered clause and literal lists, including repetitions. [PostEncoding](PostEncoding.lean) checks widths on the actual fixed formula and proves bare-bitstring SAT equivalence. The malformed-stream smoke checks exercise width, header, index and trailing data.
- [PostSize](PostSize.lean) proves a numeric polynomial upper bound on actual declared vertices and then on the actual fixed clauses, literal occurrences and written bits. For $S=q+1$ states and window width $W$, the decoder emits at most $3(2W+1)+3S+(S+10)(3S+1)$ new rows. A layer adds at most $9(S+4W)$ rows beyond that decoder. Initialization adds at most $S+4W$ rows beyond the $n+1$ input-net rows. Final observation currently uses the full decoder. In particular every layer and the final decoder retain all named signal wires. These bounds include retained constants and unused outputs.

The executable path uses explicit finite sums and products, table lookup, local Boolean nodes, array append and indexed reads, and native bit primitives. The transitive axiom checks also reach proof arguments for bounds and correctness. A source import walk over the experiment and producer roots reached nine isolated modules including the size, evaluation and controls modules, and fifteen producer modules. The crossed library boundaries are Lean/Std and pinned Mathlib. The generator and audits use neither Frontier nor CSLib. The separate [Frontier reference](../frontier-transport/README.md) retains its own pins and replay.

## Matched execution controls

[PostControls](PostControls.lean) evaluates the actual rows with the ordered array evaluator from [PostEval](PostEval.lean), whose result is checked against the existing circuit evaluator. The `revisit` table is the same nine-row typed control as the accepted [Frontier comparison](../frontier-transport/WritableTransport.lean). The additional probes include all three writes, a missing action and moves onto both window edges at cutoff. Columns count materialized records, including constant rows. Step rows are the aggregate over all layers.

| Control | Status | Init | Step rows | Final rows | Vertices | Non-input rows | Nonleaf | Operands | Clauses | Literals | Bits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Empty, fuel 0 | accepted | 6 | 0 | 29 | 35 | 35 | 15 | 30 | 66 | 126 | 1,027 |
| Revisit, true, fuel 7 | accepted | 70 | 3,738 | 202 | 4,010 | 4,009 | 3,751 | 7,081 | 11,094 | 25,258 | 350,567 |
| Revisit, false, fuel 7 | rejected | 70 | 3,738 | 202 | 4,010 | 4,009 | 3,751 | 7,081 | 11,094 | 25,258 | 350,567 |
| Revisit, true, fuel 6 | exhausted | 62 | 2,868 | 190 | 3,120 | 3,119 | 2,893 | 5,473 | 8,596 | 19,544 | 271,289 |
| Missing action, empty, fuel 0 | stuck | 14 | 0 | 118 | 132 | 132 | 96 | 192 | 325 | 709 | 7,048 |
| Three writes | accepted | 33 | 783 | 105 | 921 | 921 | 814 | 1,544 | 2,466 | 5,554 | 66,047 |
| Right edge at cutoff | accepted | 15 | 120 | 52 | 187 | 187 | 140 | 268 | 456 | 992 | 9,857 |

The historical Frontier empty case has 5,266 variables and 429,875 bits, with a 5.480-second invocation including startup and imports. Substitution in the [verified reference wire polynomial](../frontier-transport/TableauCNF.lean) gives 827,349 variables for either fuel-7 word and 608,955 for fuel 6. Historical measured clause, bit and time figures are unavailable for those nontrivial reference cases. No reference rebuild was needed. These are matched semantics and structural comparisons. The two paths lack matched construction-stage timings. [Accepted reference verification](../../docs/research/machine-foundation-validation.md#numbering-invariance-and-concrete-generator)

The proofs reuse local circuit equation uniqueness, tape frame laws and the legal trace theorem. Proof work in this experiment concentrated on prefix evaluation, finite-coordinate indexing, scan and transition selection, and a remaining-room invariant. An initial representation using the recursive Fin case eliminator caused repeated output lookup and timed out on the larger smoke probe. Direct index branching and materialized batch boundaries fixed that path. Each signal filters the finite situation list and queries the table again, while the resulting selector wires are shared. Batch output materialization and array growth allocate runtime storage. The timed controls record construction and representation counts in one interval and serialization and bit length in another. The row and operand counts do not price those operations in a bit machine. The ordered array evaluator isolates execution of the graph from construction and CNF serialization.

## Reproduce

Baseline for Issue #149 is `8f2f2f53dcb88dc13b2ca264171fc4189a8f2f74`. Use Lean 4.36.0 and the existing production manifest with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set `PROJECT` to this checkout and `PRODUCER` to its `lean/` directory or to a byte-identical pinned producer with built objects. Use a fresh writable absolute directory for `OBJECTS`. From Bash, with the pinned Lean and Lake binaries on PATH, run the following. Logs use both streams and the loop stops on the first failure.

```bash
set -euo pipefail
mkdir -p "$OBJECTS"
cd "$PRODUCER"
lake --no-build build
lake env lean -DwarningAsError=true Audit.lean
producer_path="$(lake env printenv LEAN_PATH)"
cd "$PROJECT/experiments/native-post"
export LEAN_PATH="$producer_path:$OBJECTS"
for module in PostNet PostLayer PostRun PostCNF PostBits PostEncoding PostSize PostEval PostControls; do
  { time lean -DwarningAsError=true -o "$OBJECTS/$module.olean" "$module.lean"; } \
    2>&1 | tee "$OBJECTS/$module.log"
done
```

`PostControls` prints separate construction-plus-counts and serialization-plus-length intervals from within the executable probe. Import loading, elaboration and the surrounding checks contribute to the command's wall time. The isolated checks use actual compiled local imports and the existing production object cache. The production Lean workflow excludes this experiment by path. Independent replay and review are still pending.

### Recorded verification

The retained producer checkout at `54ebe6fd8f3bcb540ffac3179e7d522a87bc10c6` has identical `lean/` and workflow contents at the #149 baseline. Its nine package checkouts were clean and matched the manifest. Using Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the producer trace check found 6,119 jobs current in 4.299 seconds. The strict producer audit checked 5,111 declarations in 6.364 seconds. Source acquisition was a fresh checkout in the same thread, with the producer cache retained. Additional dependency compilation and cache reacquisition were both zero. Sampled free space stayed above 7,392,000 KiB, compared with the 235,000 KiB floor.

The nine fresh experiment compilations took 7.065, 40.023, 3.200, 1.882, 4.728, 2.006, 6.602, 1.841 and 3.364 seconds wall time in the order above. The compilation count includes the executable controls in the last module. All 26 transitive reports contained only the allowed `propext`, `Classical.choice` and `Quot.sound`. The final logs contained zero warnings. Intermediate checks fixed finite-index elaboration and explicit block projection, and the absent Mathlib size object was avoided by using core logarithms and `BitVec`. The final probes test the actual decoder and both edge positions.

In that run construction plus counts took 1.545 ms for the empty instance and 85.550, 82.606 and 52.216 ms for the three revisit cases in table order. Serialization plus bit length took 0.583 ms for the empty case and 199.968, 211.407 and 152.840 ms for the revisit cases. These are single-run in-process samples on the retained cloud machine.

## Encoded-request continuation

Issue #151 adds a checked request codec, the encoded SAT reduction and an observed clause/bit construction path with exact output erasure. [Encoded requests and charges](encoded-requests.md)

## Recommendation at Issue #149


Continue the native experiment at the encoded table, length and fuel boundary, subject to researcher review. The direct window representation and observed sizes support that choice. Before a charged bound, choose the operation model and account for the actual indexing, finite-table, allocation, and bit-emission operations. Effective uniformity and the correspondence between circuit event features and the existing selectively erased observer packets also remain open. Keep the accepted Frontier proof as the independent reference. [Issue #149](https://github.com/barriecooper/computational-representation-theory/issues/149) · [Researcher transfer decision](https://github.com/barriecooper/computational-representation-theory/issues/143#issuecomment-7404263704)
