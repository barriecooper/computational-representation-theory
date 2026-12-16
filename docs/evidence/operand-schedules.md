# Once-only schedule search measurements

[Issue #310](https://github.com/barriecooper/computational-representation-theory/issues/310) · [Policy and checked statements](../mathematics/incidence/operand-incidence.md#exact-space-under-a-fixed-execution-policy) · [Control definitions](../../lean/CRT/Examples/Representations/Unfolding/ScheduleChecks.lean)

## Scope

These are single Lean interpreter measurements on the prepared cloud checkout at `fc31b5d`, with compilation already complete. They measure different tasks. Budget decision can merge feasible pending sets. Enumeration must return every legal order. Optimization also scans budgets and recovers a witness. The timer excludes Lake startup and printing. These are neither native-code benchmarks nor asymptotic guarantees.

| Six-vertex query | Result | Elapsed ms |
| --- | --- | ---: |
| Enumerate orders | 8 | 0.589 |
| Compute distinct costs | 3 | 1.181 |
| Fit three slots | Yes | 0.293 |
| Optimize and recover an order | Peak 3 | 1.914 |
| Least-ready order and its peak | Peak 5 | 0.127 |

For the second family every vertex is independent and every value is an output. With budget $n$ all $n!$ orders are feasible. The decision search encounters pending subsets of a given size in the same layer. No symmetry quotient is taken.

| Vertices | Orders | Enumeration ms | Budget decision ms |
| ---: | ---: | ---: | ---: |
| 5 | 120 | 3.310 | 0.621 |
| 6 | 720 | 72.230 | 1.309 |
| 7 | 5040 | 2907.423 | 3.781 |

## Reproduction

After building the pinned project, save the following probe outside the checkout as `/tmp/measure310.lean` and run `scripts/lean-dev exec lake env lean --run /tmp/measure310.lean` from the repository root. The full command took 5.228 seconds in this sample. The probe imports checked declarations and adds no proof evidence.

```lean
import CRT.Examples.Representations.Unfolding.ScheduleChecks
open Incidence OperandDAG.Six

def bench (name : String) (work : Unit → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let result := work ()
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{name} result {result}, {elapsed} ns"

def independent (n : Nat) : RootedPorts (Fin n) where
  arity _ := 0
  operand _ i := Fin.elim0 i
  outputCount := n
  output := id

def main : IO Unit := do
  let p := serial.ports
  bench "orders" fun _ => (p.orders 6 allWork).card
  bench "costs" fun _ => (p.costs allWork).card
  bench "fit" fun _ => (p.fits allWork 3).toNat
  bench "optimize" fun _ => ((p.optimize allWork).map Prod.fst).getD 0
  bench "greedy" fun _ => p.peak allWork allWork (p.greedy 6 allWork)
  for n in [5,6,7] do
    let q := independent n
    bench s!"{n} fits" fun _ => (q.fits Finset.univ n).toNat
    bench s!"{n} orders" fun _ => (q.orders n Finset.univ).card
```
