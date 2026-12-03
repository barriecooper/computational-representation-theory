# Restricted TM0 transport to the Frontier tableau

[Issue #135](https://github.com/barriecooper/computational-representation-theory/issues/135) commissioned this isolated experiment from the accepted [PR #134 baseline](https://github.com/barriecooper/computational-representation-theory/commit/db2f9500c5a331112fffc7d8bcea246b789b9299). The consumer uses [the exact patched Frontier closure](../../docs/research/machine-foundation-validation.md#one-lemma-lake-trial).

## Statement and representation

Take any local finite table over the blank and two Boolean codes whose successful entries all move right. The table may have arbitrarily many finite states, may branch on either Boolean value or blank, and may keep advancing on blank indefinitely. Local input is the Boolean word with false encoded as 1 and true as 2. Code 0 is blank. Frontier reads the original Boolean word, using `none` for blank. Initialization takes zero external steps because the fragment reads the original input through the read-only tape. There are zero work tapes. Supporting writes or left moves needs a different representation proof.

At a live simulation point the local absolute head is a natural coordinate `p` and the local tape still agrees with the initialized tape. The source's relative head symbol is the symbol at `p`. Frontier's shifted position is `min p x.length + 1`, including its right boundary for empty input or when the local head runs past the word. It reads blank at that boundary. Frontier's finite state stores the local control and the remaining fuel as an element of `Fin (fuel + 1)`. The compiler's transition depends only on that state and the symbol read. Its state space and transition function are independent of the input word.

Each successful Post move uses one external step and decrements the counter. `simulate_legal` gives the live representation after exactly the number of events in a local legal trace, within the counter bound. If that trace ends at a terminal inspection or uses all the fuel, `halts_after_legal` identifies its length plus one as the first halted external horizon. Terminal inspection takes one additional external action. An accept row emits true while halting. A reject row halts silently. A missing entry halts silently and represents local stuckness. A successful entry with zero remaining fuel halts silently and represents exhaustion. The local classification distinguishes these cases even though the three negative outcomes have the same external output. Accept and reject rows have priority at zero remaining fuel. The external run can be padded after halt by repeating the stable configuration. These counts concern Post moves and external actions, with one terminal inspection and explicit horizon padding. They give no bit-time or tableau generation bound.

For each finite table in this fragment, Boolean word `x` and local fuel `f`, the simulator halts by `f + 1`. Its output is `[true]` exactly when the local bounded run classifies as accepted. At external horizon `T = f + 1 + x.length` the corresponding Frontier tableau output wire equals the decision of that local proposition. The length condition `x.length < 2 * T` holds even when both input length and fuel are zero. The extra horizon cannot enable a late local acceptance because the simulator has already halted. The source uses `evalOutput_gates` directly and proves that a live simulator output is empty. A separate running machine provides a checked negative control for inferring halt from the tableau output alone.

The exact model comes from CSLib’s pinned [configuration and action](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Computability/Machines/Turing/MultiTape/Configuration.lean) and [deterministic step](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean), and Frontier's [run decomposition](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Machines/Turing/MultiTape/Deterministic.lean) and [tableau correctness](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau/Correct.lean).

## Reproduce

Set `PROJECT` to this repository, with [the pinned local Lean build](../../lean/README.md#reproduce-the-verification) available under `$PROJECT/lean/.lake/build`. Put the actual Lean and Lake 4.36.0 binaries on PATH. In a disposable Frontier checkout at `eb7faf65e4cc45c81ec0eedc8d0932e394342066`, use the documented [Lake trial procedure](../../docs/research/machine-foundation-validation.md#reproduce-the-lake-trial) to build the experimental manifest and populate its writable package checkouts, restore the listed Mathlib roots, and apply the exact [one-line PMF patch](../../docs/research/machine-foundation-validation.md#one-lemma-lake-trial) at CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22`. The producer manifest supplies Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use writable cache directories as described there.

```sh
printf '%s  lake-manifest.json\n' \
  3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0 | sha256sum -c -
lake env "$PROJECT/lean/.lake/packages/mathlib/.lake/build/bin/cache" get \
  Mathlib.Computability.TuringMachine.PostTuringMachine
lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct
lake env sh -c 'export LEAN_PATH="$LEAN_PATH:$1/lean/.lake/build/lib/lean"; exec lean -DwarningAsError=true "$1/experiments/frontier-transport/Transport.lean"' sh "$PROJECT"
```

The source file includes the transitive axiom audit, including the upstream tableau root. Its local controls are kernel-checked reductions. Frontier's actual deterministic `step` selects the unique action noncomputably, so the external controls use the checked step equation.
