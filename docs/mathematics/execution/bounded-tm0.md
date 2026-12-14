# Bounded Mathlib TM0 pilot

[Topic overview](README.md)

How can we certify that a bounded run follows the transition rules? This example uses the Mathlib Post Turing machine at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lean 4.36.0.
The only newly imported Mathlib entry point is
`Mathlib.Computability.TuringMachine.PostTuringMachine`.
[Commission](https://github.com/barriecooper/computational-representation-theory/issues/127)

## Model and certificates

The adapter takes already coded input. States and symbols use `Fin (n+1)`
with zero as the start and blank, respectively. A vector indexed by the state
contains accept, reject or active rows. An active row contains a symbol-indexed
vector of optional state and Mathlib statement pairs. The dimensions and
finite types enforce well-formedness, including destination and write codes.
Terminal rows take precedence and missing active entries are stuck. The
adapter uses Mathlib's `Tape`, `Cfg`, `Stmt` and `step`. Its only extra
configuration data is the absolute integer head coordinate. Each successful
step executes one Post write or move.

- `next_relative`, `next_relative_iff` and `next_none_iff` certify the projection
  and lift of individual steps. `initial_relative`, `initial_read_nat` and
  `initial_read_left` give the initialization semantics. Nonnegative reads use
  blank-extended list lookup. Negative reads are blank.
- `observed_legal` certifies the chronological full trace and its length bound.
  `Legal.reaches` projects any such path into Mathlib reachability.
  `accepts_iff` characterizes acceptance by a bounded legal path to an accept
  row. The final classification inspects the endpoint even at zero fuel.
  An active entry with a successor is exhausted at that endpoint.
- `compiled_agrees` applies the generic erasure theorem for any support and
  incoming observer state, including the empty support. `compiled_count`
  factors the occurrence-only counter through the full trace length.
  `compiled_add` inherits fuel segmentation. The product uses the existing
  union-of-supports runner and its projection laws. The controls also exercise
  selected right-move displacements and ordered traces.
- `Legal.window` bounds displacement relative to the starting head and
  frames the cells outside the resulting head interval for each legal prefix.
  `window_at_horizon` gives the inclusive input-aware window
  `[-T, max(0,L-1)+T]`. Its initial content includes every input cell, although
  the visited footprint may be smaller. `window_width` gives
  `max(1,L)+2*T`, including empty input and zero horizon. Prefix indices
  from zero through T give T+1 potential rows.

The adapter projection and the local read/frame invariants are separate
certificate targets. Generic observer extraction, publication rights and
granular proof replay remain separate projects.

## Four-step walk

The canonical control starts the five-state walk on input `[1]`. It reports exhaustion with three steps of fuel and acceptance with four. The classification includes the final inspection, even when all fuel has been spent. The same control checks the exact tape and recorded events. [Checked walk and cutoff cases](../../../lean/CRT/Controls/Machines/TM0.lean#L30)

## Operational tariff

The operational cost interpreters return the machine and observer result
alongside charges. `runFullCosted_result` identifies the full result with
canonical observed execution for any incoming state. `runFullCosted_charge`
gives the full tariff, and
`runCompiledCosted_eq` gives the selected or erased tariff and its result
agreement. The generic empty-support branch omits tags, masks, producers,
packets and observer updates. Product observers share emission according to
the generic product-support laws.

Each test includes one state-vector read, at most one symbol-vector read,
and an outcome dispatch. Each successful transition includes one tape
primitive and at most one head increment or decrement. There is one
additional classification probe with no tape update or packet creation.
`compiled_probe_bound` bounds total probes between successful steps plus one
and successful steps plus two, and by fuel plus one. The extra probe beyond
the final classification is the failed successor test at early halt.
`compiled_transitions_eq_trace_length` identifies the actual compiled
transition charge with the chronological legal trace length.
`compiled_transitions_le_fuel` bounds that count by fuel, and
`compiled_transitions_independent` gives equality across support, observer and
incoming state choices. `compiled_lookup_tape_bound` bounds the sum of state
reads, the symbol-read upper bound and tape operations by `3 * fuel + 2`.

Full emission charges one tag dispatch, the two producer units, one packet
and one observer invocation per transition. The tag uses at most two
integer comparisons. A displacement producer uses one subtraction and a
coordinate producer returns a stored field. Selected emission uses the
generic mask tariff, at most six selection units and two producer units
per successful transition. Counts of observer invocations are separate
from observer-internal work. For the controls, that work is a counter
increment, a cons, or an option read and integer addition per retained
packet. Reversing a trace for chronological display is an extra linear pass.

The tariff assumes unit access to prebuilt indexed vectors and unit source
operations on stored codes, integer coordinates and Mathlib tape primitives.
Preparing a dense table with Q states and A symbols uses at most Q rows and
Q×A entries, plus the external input encoding and storage for L symbols.
The support compiler scans three masks and builds a three-entry mask vector
on the nonempty path. These setup costs are outside the run charges. This
model does not bound native integer bit costs, compiler allocations,
reference-counting behaviour or native elapsed time.

## Shared bounded circuit

The integrated Native Post construction encodes the state, absolute head and symbols inside the finite window as one-hot wires. One circuit layer scans the current symbol, shares the selected action, and updates the named features. The checked simulation stutters after a terminal or missing row. The last decoder inspects status at the fuel cutoff without advancing the machine. Boolean word coordinates remain symbolic until the fixed-input CNF units are emitted. [Native circuit and SAT refinement](native-post/README.md)

## Next decision

Before commissioning tableau, CNF or uniform circuit generation, check the
narrow target closures in CSLib/Frontier and legacy Complexitylib for actual
compatibility and trust. Compare combined transitions with Post microsteps,
output predicates with halted acceptance, local constraint arity, encodings,
and explicit simulation and emission bounds. Keep descriptive complexity as
a relational research lead. [Foundation assessment](../../research/machine-foundation-assessment.md)
