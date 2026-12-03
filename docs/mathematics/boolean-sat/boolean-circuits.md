# Boolean circuits and Tseitin CNF

[Topic overview](README.md)

The fixed basis is AND, OR and NOT, with Boolean constant leaves and input leaves labelled by indices in `Fin m`. AND and NOT suffice to express all Boolean functions by finite truth-table expansion. The syntax offers these operations at their fixed arities, including ordered repeated ports and arbitrarily many uses of a wire. Each stored vertex produces one wire. The output selects a single wire and can select a leaf. A circuit with no input bits still has a vertex for its output. All stored vertices, including unused gates, participate in the equations and execution. [Issue #114](https://github.com/barriecooper/computational-representation-theory/issues/114)

## Evaluation and representation

A table has `n` indexed rows and a rank bound `R`. Every operand has strictly lower rank than its user. Ties and gaps in the rank are allowed. The adapter takes an enumeration of any finite ranked `OperandDAG` in the fixed basis and carries its ordered operand lists and selected output across that enumeration. There is no reachability test. The schedule visits the rank buckets in increasing order and contains each row once. The executable interpreter computes each row from the values already stored. Induction on the rank proves the equations for every wire. A second rank induction forces any two satisfying assignments for the same input to agree.

The typed presentation has one Boolean vertex sort and an occurrence at every producing row. Port zero is the result. The following ports are the ordered operands. An occurrence witness is the tuple of Boolean port values satisfying that label's equation. Thus the wire assignment determines the whole occurrence witness, even when two ports refer to the same wire. For fixed input, the input positions are enforced by their model labels. The boundary section packages these assignments across inputs, and restricting it to a singleton retains the same evaluation there.

### Frontier tableau circuits

The isolated Frontier experiment uses the input and gate indices directly as local row numbers. Its well-formedness hypothesis makes every operand earlier than the row that reads it. An explicit output bound admits selected input wires, constant wires and earlier gates. The trace solves the local equations, so uniqueness gives the same value at every wire, and the typed incidence model inherits these values. The writable machine application uses a length-indexed tableau and retains all stored rows, including constants and unused gates. [Transport statement and reproduction](../../../experiments/frontier-transport/README.md#ordered-circuit-and-incidence-transport)

## Counts and execution costs

Write `m` for the number of available input bits, `n` for stored wires and `g` for stored AND, OR and NOT gates. The schedule charges exactly `g` gate executions and visits `n - g` leaf rows. Input initialization is a separate operation when the `m` external bits are loaded into a table. Each input row reads its indicated bit, including repeated reads of an index. Each constant row stores a Boolean, every visit extends the table, and the output is one wire read. The implementation scans `n` indices for each of the `R` buckets. It materializes the operand-bearing schedule by concatenating bucket lists and looking up their rows. The persistent table uses a chain of overrides, so an individual read can traverse up to `n` entries. The costs of rank and row access, index comparisons, bucket and schedule construction, input lookup, and storage are separate from the charged gate count.

The intrinsic witness class fixes `m`, permits all finite tables in this basis and uses stored gate count. The shared circuit computes NOT once and supplies its wire to both AND ports. The duplicate version computes NOT twice. Both compute the same function with stored gate counts two and three. The example supplies a budget-two witness and leaves the minimum intrinsic cost open.

## Translation and encoding

The emitted formula uses Lean's pinned `Std.Sat.CNF` semantics. Each stored vertex has a variable, including vertices absent from the emitted literal list. AND and OR emit three clauses with seven literal occurrences, NOT emits two with four, a constant emits one unit, and the output emits one true unit. Multiple rows can name the same external input index. Two binary clauses per input row enforce equality with the first such row, including the representative itself. Unused external input indices require no clauses. The general bounds derived from the emitted lists are `3n + 1` clauses and `7n + 1` literal occurrences. They count repetitions and retain tautological clauses.

For a fixed input, require each input row's variable to agree with that input. The formula then holds exactly for the circuit equations with output true. There is a satisfying extension precisely when evaluation returns true, and in that case the extension to all declared variables is unique. In the existential direction a satisfying assignment reads an input from the representatives and chooses false for unused input positions. This establishes equisatisfiability under existential input. It also explains why omitting the alias clauses would change the answer for a circuit using two separate rows labelled with the same input index.

For a binary serialization, encode `n + 1` with the Elias gamma code. Encode each clause by a nonzero two-bit length tag for lengths one through three, and terminate the clause sequence with the zero tag. Encode each literal by its sign bit and the zero-based wire index in exactly `w = ⌈log₂(n + 1)⌉` bits, with leading zeroes. Given the header, the decoder knows the width and can reject out-of-range indices. For `c` emitted clauses and `L` literal occurrences the exact bit count is
`2⌊log₂(n + 1)⌋ + 1 + 2(c + 1) + L(1 + w)`.
The checked list bounds give `O((n + g + 1) log(n + 2))` bits. This is a prose derivation for the specified serialization. The Lean translation emits the CNF data structure. It visits every row and may scan up to `n` rows for each input representative lookup, with input-index comparisons and row access charged separately. Neither the output-length calculation nor the stored gate count gives a machine-model time bound for this implementation.

For the writable Frontier tableau, the fixed-input theorem composes with the local legal-trace theorem for every finite table over the Boolean-coded alphabet. The declared range has size `V = n + G` for input length `n` and stored gate-entry count `G`. The exact polynomial for `G` includes the fuel-dependent control cardinality and both initial constants. The clause and literal bounds above apply with `V` as the row count. The isolated experiment checks the framing inequality at a supplied index width. Adding explicit input-fixing clauses and proving a charged encoded writer remain separate tasks. [Tableau CNF statements](../../../experiments/frontier-transport/README.md#local-tseitin-composition)

Deterministic circuit evaluation takes a circuit and a specified input. Circuit satisfiability asks whether there exists an input with true output. Witness verification takes a proposed assignment and checks its local constraints and the output unit. A polynomial-time Turing reduction requires an effective encoding of circuit instances and a charged translation on that encoding.

## Limits and next milestones

Issue #117 supplies the [bounded-interface SAT algorithm and restricted summary bounds](bounded-interface-sat.md). Machine tableaux and effective uniform circuit families come next, with a distinction between uniform P and nonuniform P/poly. Proof-complexity work follows.

Before extrapolating any future lower bound, check its witness class, uniformity, input encoding, and whether it extends beyond the chosen decomposition or proof system. Check relativization, natural proofs where applicable, and algebrization before claiming a general separation. This bridge establishes no P versus NP inference.
