# Bounded TM0 transport to the Frontier tableau

[Issue #135](https://github.com/barriecooper/computational-representation-theory/issues/135) commissioned this isolated experiment from the accepted [PR #134 baseline](https://github.com/barriecooper/computational-representation-theory/commit/db2f9500c5a331112fffc7d8bcea246b789b9299). The consumer uses [the exact patched Frontier closure](../../docs/research/machine-foundation-validation.md#one-lemma-lake-trial).

## Accepted read-only transport

Take any local finite table over the blank and two Boolean codes whose successful entries all move right. The table may have arbitrarily many finite states, may branch on either Boolean value or blank, and may keep advancing on blank indefinitely. Local input is the Boolean word with false encoded as 1 and true as 2. Code 0 is blank. Frontier reads the original Boolean word, using `none` for blank. Initialization takes zero external steps because the fragment reads the original input through the read-only tape. There are zero work tapes. The writable experiment below uses a separate representation.

At a live simulation point the local absolute head is a natural coordinate `p` and the local tape still agrees with the initialized tape. The source's relative head symbol is the symbol at `p`. Frontier's shifted position is `min p x.length + 1`, including its right boundary for empty input or when the local head runs past the word. It reads blank at that boundary. Frontier's finite state stores the local control and the remaining fuel as an element of `Fin (fuel + 1)`. The compiler's transition depends only on that state and the symbol read. Its state space and transition function are independent of the input word.

Each successful Post move uses one external step and decrements the counter. `simulate_legal` gives the live representation after exactly the number of events in a local legal trace, within the counter bound. If that trace ends at a terminal inspection or uses all the fuel, `halts_after_legal` identifies its length plus one as the first halted external horizon. Terminal inspection takes one additional external action. An accept row emits true while halting. A reject row halts silently. A missing entry halts silently and represents local stuckness. A successful entry with zero remaining fuel halts silently and represents exhaustion. The local classification distinguishes these cases even though the three negative outcomes have the same external output. Accept and reject rows have priority at zero remaining fuel. The external run can be padded after halt by repeating the stable configuration. These counts concern Post moves and external actions, with one terminal inspection and explicit horizon padding. They give no bit-time or tableau generation bound.

For each finite table in this fragment, Boolean word `x` and local fuel `f`, the simulator halts by `f + 1`. Its output is `[true]` exactly when the local bounded run classifies as accepted. At external horizon `T = f + 1 + x.length` the corresponding Frontier tableau output wire equals the decision of that local proposition. The length condition `x.length < 2 * T` holds even when both input length and fuel are zero. The extra horizon cannot enable a late local acceptance because the simulator has already halted. The source uses `evalOutput_gates` directly and proves that a live simulator output is empty. A separate running machine provides a checked negative control for inferring halt from the tableau output alone.

The exact model comes from CSLib’s pinned [configuration and action](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Computability/Machines/Turing/MultiTape/Configuration.lean) and [deterministic step](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean), and Frontier's [run decomposition](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Machines/Turing/MultiTape/Deterministic.lean) and [tableau correctness](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau/Correct.lean).

## Writable bidirectional transport

[Issue #137](https://github.com/barriecooper/computational-representation-theory/issues/137) extends the experiment from the accepted [PR #136](https://github.com/barriecooper/computational-representation-theory/pull/136) merge at `0e7a0fe`. [WritableTransport.lean](WritableTransport.lean) covers every `Table q 2`, including writes of blank and both head directions. The encoding is a bijection between the three local codes and `Option Bool`. The work tape stores the same symbol at every absolute integer coordinate, and its head uses the local absolute coordinate. This includes negative cells, blank cells and cells beyond the original input.

CSLib initializes the read-only input head at shifted position 1, with boundary blanks and an entirely blank work tape at cell zero. The copy state advances both heads for each input bit and writes it into the work tape. The right input boundary triggers one left work-head movement into the rewind state. The rewind scans left over the copied bits. The first work blank is at cell -1, which also handles empty input. It triggers one right movement into simulation at cell zero, with the original fuel. No marker is written and the input head stays at the right boundary. The copy invariant records the shifted input position, work position, exactly the copied prefix and empty output. The rewind invariant preserves the whole copied tape and counts the bits left to cross. These phases take exactly `2 * x.length + 2` actual machine actions.

Every successful Post microstep takes one external action and consumes one unit of local fuel. The legal-prefix theorem preserves control, head, all cells, remaining fuel and empty output. The first halt after a completed prefix of length `j` occurs at `initTime x + j + 1`. The last action inspects the endpoint. Accept and reject take priority at zero fuel. A missing entry and a move or write with no remaining fuel halt silently. Only local acceptance appends true, and all later horizons preserve the halted configuration. The checked live-output counterexample in [Transport.lean](Transport.lean) applies to the same upstream tableau semantics.

At horizon `T = initTime x + fuel + 1`, the actual Frontier output wire equals the local bounded classification's acceptance bit. The horizon satisfies `x.length < 2 * T` for every input, including empty input at zero fuel. The wire is true exactly when a local accepting legal trace of length at most fuel exists. Controls check copying an empty word and a two-bit word, crossing the origin to write and revisit a negative cell, passing the right end, rejection, stuckness, and exact, insufficient and zero fuel. The zero-fuel terminal accept case reaches a true tableau wire.

The translated finite control has exactly `(q + 1) * (fuel + 1) + 2` states, including the two initialization states. The action count concerns the mathematical compiled machine. An effective construction would need an encoding for states, counters and the transition table, together with costs for enumerating and writing them. Bit-time simulation and effective tableau generation are separate statements. In particular, the budget changes the machine and state-space size, so this result gives no fixed-machine uniformity bound. The remaining adoption, CNF and generator checks are recorded in [validation](../../docs/research/machine-foundation-validation.md#writable-bidirectional-transport).

## Reproduce

Set `PROJECT` to this repository, with [the pinned local Lean build](../../lean/README.md#reproduce-the-verification) available under `$PROJECT/lean/.lake/build`. Put the actual Lean and Lake 4.36.0 binaries on PATH. In a disposable Frontier checkout at `eb7faf65e4cc45c81ec0eedc8d0932e394342066`, use the documented [Lake trial procedure](../../docs/research/machine-foundation-validation.md#reproduce-the-lake-trial) to build the experimental manifest and populate its writable package checkouts, restore the listed Mathlib roots, and apply the exact [one-line PMF patch](../../docs/research/machine-foundation-validation.md#one-lemma-lake-trial) at CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22`. The producer manifest supplies Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use writable cache directories as described there.

```sh
printf '%s  lake-manifest.json\n' \
  3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0 | sha256sum -c -
lake env "$PROJECT/lean/.lake/packages/mathlib/.lake/build/bin/cache" get \
  Mathlib.Computability.TuringMachine.PostTuringMachine
lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct
for source in Transport WritableTransport; do
  lake env sh -c '
    export LEAN_PATH="$LEAN_PATH:$1/lean/.lake/build/lib/lean"
    exec lean -DwarningAsError=true "$1/experiments/frontier-transport/$2.lean"
  ' sh "$PROJECT" "$source"
done
```

Both source files include transitive axiom audits, including the upstream tableau root. The local controls use kernel-checked reductions. Frontier's actual deterministic `step` selects the unique action noncomputably, so the external controls use the checked step equation.

## Ordered circuit and incidence transport

[Issue #139](https://github.com/barriecooper/computational-representation-theory/issues/139) follows the accepted [PR #138](https://github.com/barriecooper/computational-representation-theory/pull/138). [CircuitTransport.lean](CircuitTransport.lean) maps the Frontier input prefix and gate suffix to local rows at the same wire numbers, with wire number as rank. Frontier's constants, NOT, AND and OR each translate to one row. The port-number list agrees exactly, including order and repetitions. Every stored entry gets a row, so fanout uses the same wire number and unused gates retain their rows. The selected output can be any in-range wire.

The adapter requires `Program.IsCodeFrom signature n 0 gs` and an in-range output. Frontier's raw evaluator defaults to false for an absent argument slot, an out-of-range operand in the current prefix or an out-of-range output. The validity hypotheses exclude those cases. Frontier's gate and input equations make its trace a solution of the local row equations. The local rank-based uniqueness theorem identifies every wire with the local assignment, and the existing incidence equivalence transports that assignment to the typed presentation.

For a fixed table, input length `n` and fuel `f`, the adapter uses the actual Frontier tableau at horizon `T = 2 * n + f + 3`. Its length-indexed input `x : Fin n → Bool` becomes `List.ofFn x` in Frontier and in the accepted local simulation theorem. Each wire evaluation is preserved, and local output true is equivalent to a legal accepting execution within fuel. Frontier's well-formedness and output-range theorems discharge the adapter's hypotheses on this circuit.

With `G` upstream gate entries there are exactly `n + G` local rows, including the `n` input leaves. `G` includes constant entries, which become leaves under the local gate-count convention. Each translated gate entry has its original operand slots, with at most two per entry. For the writable tableau, `G = 2 + (T + 1) * blockSize 1 (Control q f) T`. The checked closed form expands the block size in the horizon and the exact control cardinality, which depends on fuel. Wire numbers and framing still need an encoding and charged serializer. The [local Tseitin theorem](../../docs/mathematics/boolean-sat/boolean-circuits.md#translation-and-encoding) applies to the resulting circuit. Frontier's succinct CNF comparison and effective generation remain separate.

### Reproduce the circuit adapter

Run from the same disposable Frontier workspace after the [pinned build and cache steps](#reproduce). Keep its Lake environment, and set `PROJECT` to the absolute repository path. The Lake invocation checks the earlier read-only source and compiles the writable source into the isolated module directory. The circuit adapter imports that writable object and is compiled into the same directory. The CNF check imports the resulting circuit adapter object and produces the object for the input-fixing proof. The executable CNF layer imports that proof. The finite transition table imports the writable transport object directly. The files themselves live outside the production Lake package. Run the block in Bash to retain both output streams in the replay log and propagate a failed Lean check through `tee`. The approved PMF patch makes Lake report `warning: cslib: repository has local changes:` followed by the package path. See the [warning inventory](../../docs/research/machine-foundation-validation.md#warning-inventory) for the scope of that diagnostic.

```bash
set -e -o pipefail
export PROJECT
export EXPERIMENT="$PROJECT/experiments/frontier-transport"
export ARTIFACTS="$PWD/experiment-build"
mkdir -p "$ARTIFACTS"
lake env bash -c '
  set -e
  export LEAN_PATH="$ARTIFACTS:$LEAN_PATH:$PROJECT/lean/.lake/build/lib/lean"
  cd "$EXPERIMENT"
  time lean -DwarningAsError=true Transport.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/WritableTransport.olean" WritableTransport.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/CircuitTransport.olean" CircuitTransport.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/TableauCNF.olean" TableauCNF.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/FixedTableauCNF.olean" FixedTableauCNF.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/ExecutableCNF.olean" ExecutableCNF.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/ControlTable.olean" ControlTable.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/IndexedTableau.olean" IndexedTableau.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/CNFHeader.olean" CNFHeader.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/NumberedLayout.olean" NumberedLayout.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/NumberedCircuit.olean" NumberedCircuit.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/NumberedSemantics.olean" NumberedSemantics.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/NumberingTransport.olean" NumberingTransport.lean
  time lean -DwarningAsError=true -o "$ARTIFACTS/ConcreteTableauSAT.olean" ConcreteTableauSAT.lean
' 2>&1 | tee "$ARTIFACTS/source-checks.log"
```

For the continuation, use the preferred clean checkout of Frontier `4f395a73378a5ccaf83b5ad6b26875b4955f9080`. Use its committed toolchain and manifest, materialize only the package revisions in that manifest, and restore the same Mathlib cache roots. Run the same `Tableau.Correct` build and use a separate module output directory. The committed clean manifest supplies CSLib at the matching project pin. [Exact candidate identity and checks](../../docs/research/machine-foundation-validation.md#clean-pinned-frontier-trial)

See the [validation record](../../docs/research/machine-foundation-validation.md#ordered-tableau-circuit-transport) for the measurements and audit scope.

## Local Tseitin composition

[Issue #141](https://github.com/barriecooper/computational-representation-theory/issues/141) follows the accepted [PR #140 baseline](https://github.com/barriecooper/computational-representation-theory/commit/54ebe6fd8f3bcb540ffac3179e7d522a87bc10c6). [TableauCNF.lean](TableauCNF.lean) emits the existing local Tseitin CNF from the actual transported tableau. For specified input `x : Fin n → Bool`, a satisfying assignment agreeing with `x` exists exactly when a local accepting legal trace uses at most `f` successful Post microsteps. The satisfying extension is unique on `Fin V` under that agreement condition. Agreement remains an external predicate. Emitting input-fixing clauses is separate work. Satisfiability of the emitted formula alone means that some length-`n` input accepts. The checked controls include one formula that is satisfiable even though it has no satisfying extension for the false input, an insufficient-fuel case, and acceptance at empty input and zero fuel.

For `T = 2*n + f + 3` and `S = (q+1)*(f+1)+2`, let `B = 94*(2*T+1) + 18*S + (S+14)*(9*S+1) + 16*(S+5)`. The exact number of gate entries is `G = 2+(T+1)*B` and the declared variable range has `V = n+G` elements. Frontier gate entries include constants. Local nonleaf gates are the AND, OR and NOT rows. The variable range counts all rows, including rows whose variables might not occur. The formula has at most `3*V+1` clauses and `7*V+1` literal occurrences, including repetitions. These explicit polynomial bounds are in numeric `n,f,q`. Binary fuel uses only logarithmically many bits in the numeric budget.

The [specified encoding](../../docs/mathematics/boolean-sat/boolean-circuits.md#translation-and-encoding) gives a length bound of `2*floor(log₂(V+1))+1 + 2*(3*V+2) + (7*V+1)*(1+w)` at index width `w = ceil(log₂(V+1))`. The Lean inequality checks that arithmetic for the supplied width. Effective generation still needs charged construction of the budget-dependent machine, enumeration of the tableau and local CNF, a correct encoded writer, and the chosen input conditions. See [validation](../../docs/research/machine-foundation-validation.md#local-tseitin-composition) for the dependency and replay record.

## Fixed-input instances and executable encoding

[Issue #143](https://github.com/barriecooper/computational-representation-theory/issues/143) adds actual unit input-fixing clauses. [FixedTableauCNF.lean](FixedTableauCNF.lean) proves that row `i` names input `i` throughout the input prefix and that no suffix row is an input. It appends one unit in prefix order per bit. Ordinary satisfiability of this formula now means bounded legal acceptance on the specified word. The satisfying assignment is unique over the same `Fin V` range. The appended part has exactly `n` clauses and literal occurrences. At empty input the formula is the original CNF. The previous existential-input formula remains available.

[ExecutableCNF.lean](ExecutableCNF.lean) takes an explicit Frontier gate list, output index and typed input word. It uses upstream `Program.IsCodeFrom` to reject wrong arities and self or forward references and checks the output index. On valid code it emits the existing local circuit CNF and input units. On the actual tableau list and output these data equal the certified fixed formula. The executable bit writer uses the [specified framing](../../docs/mathematics/boolean-sat/boolean-circuits.md#translation-and-encoding). The header is gamma-coded `V + 1`, and the wire width is the least `w` with `V + 1 ≤ 2^w`. A reader supplied with `V` checks the header, then recovers every ordered literal list, including repetitions. It rejects out-of-range indices, truncated literals and trailing data. For output of the fixed-formula writer, the bitstring length suffices as reader fuel. Satisfiability under this interpretation is equivalent to bounded legal acceptance. The [self-describing reader](#explicit-tableau-numbering-and-self-describing-cnf) also recovers `V` from the header.

The checked exact bit count uses the actual emitted counts, now including the input units. The polynomial upper bound uses the wire polynomial `P = V` and replaces the width by `P`. For a fixed local table and a polynomially bounded numeric sequence `f(n)`, every word of length `n` has a fixed-instance encoding within the same polynomial size envelope. The word enters only in the appended units. This size theorem supplies no writer that operates from length alone.

[ControlTable.lean](ControlTable.lean) gives an executable mixed-radix enumeration of the compiled actions. It ranks a simulation state by `state * (f+1) + remaining`; the next two ranks are the administrative states. It visits the three input and three work symbols at each control and decodes each recorded action back to the actual writable transition. The checked enumeration uses one transition per row, exactly `9*S` rows. The record retains input movement, a possible work write, work movement, optional output and a possible successor index. No-write and writing blank are distinct. The table coordinates are an executable choice of numbering. A proof connecting them to Frontier's finite-layout and action indexing remains open.

The [validation record](../../docs/research/machine-foundation-validation.md#effective-representation-checkpoint) records the clean pinned trial, the upstream writer's interface and the remaining generator obligations.


## Explicit tableau numbering and self-describing CNF

The [Issue #143 continuation](https://github.com/barriecooper/computational-representation-theory/issues/143#issuecomment-7396185072) separates Frontier's three finite numberings from the arithmetic and the transition calls. [IndexedTableau.lean](IndexedTableau.lean) takes explicit bijections for situations, action attributes and optional control states. It checks position decoding, wire offsets, guard resolution, the actual gate at every index, the complete ordered list and the distinguished output against Frontier when the three bijections are its own. It reuses the upstream feature terms, guards and layout constants. In the writable machine, the executable transition table decodes to Frontier's action on every situation. The result therefore covers every action attribute test with the same interpretation.

The new mixed-radix order is independently executable. It uses the control-table row index for situations, follows the attribute constructors and their finite fields for attributes, and gives the halted state its own optional-state slot. A checked control swaps state slots and changes a constant at a fixed gate index. The completed attribute fold is invariant under situation permutations and selects the recorded attribute when exactly one situation is enabled. PR #145 proved acceptance at Frontier’s order. The [next checkpoint](#semantic-invariance-and-concrete-sat-generation) extends acceptance to the executable order.

Constructing the records and querying the ordered gate list accounts for exactly `9*S + (V-n)` enumeration calls under a one-call-per-record and one-call-per-gate tariff. A gate-term query depends on at most one action record, selected by its position. This tariff leaves the costs of arithmetic, list structures, validation and bit emission open. The gate-list function takes the table, numeric input length and fuel, and the numbering. The word enters the later fixed-input CNF construction.

[CNFHeader.lean](CNFHeader.lean) recovers the declared wire count from the binary gamma header. The SAT predicate then uses the existing typed reader to check and interpret the payload. Its theorem for the numbered writer at Frontier's order gives bounded legal acceptance from the bitstring alone. The checked public writer wrapper rejects any clause with fewer than one or more than three literals. The raw bit writer assumes this bound, which the fixed formula satisfies. The remaining construction and cost obligations are in [validation](../../docs/research/machine-foundation-validation.md#explicit-numbering-checkpoint).


## Semantic invariance and concrete SAT generation

The [continuation after PR #145](https://github.com/barriecooper/computational-representation-theory/issues/143#issuecomment-7396548096) verifies the generated tableau for arbitrary supplied bijections. [NumberedLayout.lean](NumberedLayout.lean) proves both layout inverses on valid positions and offsets. [NumberedCircuit.lean](NumberedCircuit.lean) proves that every gate has the right arity, that each operand is an earlier wire and that the output is in range. Its guard analysis uses the same reference classes for validity and semantic transport.

[NumberedSemantics.lean](NumberedSemantics.lean) gives equations for the actual ordered evaluator. Situation gates conjoin the state and the symbols under the heads. Each attribute gate gives the OR over its numbered situation prefix. The completed gate selects the enabled action under the one-hot condition and gives false when all situation gates are false.

[NumberingTransport.lean](NumberingTransport.lean) compares arbitrary orders at named positions through every time block. It compares scan values at their columns, relates situations by their decoded names and uses permutation invariance at the completed attribute folds. Feature conjunctions and disjunctions then agree at their named positions. Comparing against Frontier's order reuses its theorem for the actual configuration, including persistence of halted state, output and tape features. Halted blocks have no enabled situations and every attribute prefix is false. No equality of the intermediate prefixes across orders is required.

[ConcreteTableauSAT.lean](ConcreteTableauSAT.lean) defines `generate` on a typed local table, numeric input length and fuel, and a word of that length. The generator uses the concrete mixed-radix numbering and returns a self-describing CNF bitstring. The correctness theorem identifies its satisfiability with bounded local legal acceptance. The fixed formula has a unique satisfying assignment when it accepts. The concrete gate list depends on the table, length and fuel. The word is used for the input units. The theorem covers moves, writes, rejection, fuel exhaustion and empty zero-fuel inputs through checked controls.

The exact gate and variable counts are unchanged across numberings. Clause and literal bounds are proved on the actual numbered formula. The bit-size envelope is polynomial for fixed tables and polynomially bounded numeric fuel schedules. The abstract representation tariff charges each materialized action record, gate, operand, clause, literal and output bit and has a checked polynomial bound. A native runtime or bit-machine cost theorem needs additional charges for arithmetic, list lookup and input decoding. See the [validation record](../../docs/research/machine-foundation-validation.md#numbering-invariance-and-concrete-generator).
