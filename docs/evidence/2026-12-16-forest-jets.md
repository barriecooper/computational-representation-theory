# Forest folds and two-product jets, 16 December 2026

[Issue #314 and verification record](https://github.com/barriecooper/computational-representation-theory/issues/314) · [Forest statements](../mathematics/incidence/forest-repair.md) · [All-witness classification](../mathematics/incidence/two-product-jets.md)

Starting merge `ed34c0e389c98ad3d135dd7f6ca846bb3868812e`. Targeted `scripts/lean-dev exec lake build CRT.<module>` checks accompanied the following development checkpoints. Reproduce the aggregate checks with `scripts/lean-dev verify`. Exact frozen head, final local and hosted results, timing and interruptions are recorded on the linked Issue and PR.

| Selected milestones | Scope |
| --- | --- |
| abbf9a2, ca58531, c0e9584 | Actual fold, polynomial coefficient recurrence, higher boundary elimination |
| 4b5ea08, 648eaa3, 27e0950, 921692c | Sharp repair bound, square and singular controls |
| 0037f8b, f5a8480, 3ade34f | Search, frontier certificates and saturation |
| ec8dae4, 6098548, 2ff8a3f, 328a7ef | Deletion equivalence, pure replay, retained projection and batch lifting |
| 4ba846b, 3e6e31b, d396e91, 59f9eb7, eab8847 | Nested multiplication, occurrence numbering, three policies and actual coefficient slots |
| e7220fb, cdccee2, 00269e2, 773268b, d8459c1 | Final-register minor, joint exclusion, second-order slice and full fixed-witness image |
| 36448a5, d683da9, f589c9f, 456febc | Exact univariate compiler, joint closure and amplification |

## Executable control

One Lean interpreter sample in the prepared checkout after `eab8847`. The elapsed column times the search call. Loading and printing are excluded. The complete command including startup took 2.185 seconds. These are observations on one instance. The [frontier proof](../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean) is independent of measured time.

| Storage bound | Work returned | Peak returned | Elapsed ms |
| ---: | ---: | ---: | ---: |
| 1 | infeasible | — | 0.693 |
| 2 | infeasible | — | 0.401 |
| 3 | 7 | 3 | 1.586 |
| 4 | 6 | 4 | 6.889 |
| 5 | 6 | 5 | 15.657 |
| 6 | 6 | 6 | 19.482 |

Larger budgets allow more deletion subsets. No polynomial runtime bound or comparison to native implementations is inferred. Save this probe outside the repository as `/tmp/bench314.lean` and run `scripts/lean-dev exec lake env lean --run /tmp/bench314.lean` after building.

```lean
import CRT.Examples.Representations.Unfolding.ReplayFrontier
open Incidence Incidence.ReplayChecks Incidence.RootedPorts.Replay
def main : IO Unit := do
  for b in [1,2,3,4,5,6] do
    let start ← IO.monoNanosNow
    let result := shortest net Finset.univ b {5}
    let elapsed := (← IO.monoNanosNow) - start
    IO.println (b,result.map List.length,result.map (high ∅),elapsed)
```

## Interpretation

The numeric amplification identity uses a readout-slot variation and a register-coefficient variation. It is not an all-slot height estimate. Joint limits allow moving base outputs. The all-witness theorems concern the specified complex product model. No conclusion about Boolean normalization, the size-ten primary action, analytic convergence or optimal storage across arbitrary implementations is certified here.
