"""Compare Lean plans and charged witnesses to exhaustive oracles from the repo root."""
from ast import literal_eval
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

LEAN = """import CRT.Representations.Feedback.ScanGap
open Incidence Incidence.ChargedRunner Incidence.Join
def inspectPlan (r : Nat) (fibres sizes : List Nat) :=
  let ids := List.finRange (r+1)
  let w := fun (p : Fin (r+1) × Fin (r+1)) =>
    ((fibres.filter fun t => t.testBit p.1.val && t.testBit p.2.val).length,
      sizes[p.1.val]! * sizes[p.2.val]!)
  let edgeTable := Prim.matrix ids w
  let s := Prim.plan ids (Prim.query edgeTable.1) 0
  let z := Prim.tally w s
  z.1 :: z.2 :: ((ids ×ˢ ids).filterMap fun p =>
    if linksOf s p.1 p.2 then some ((r+1)*p.1.val+p.2.val) else none)
#eval IO.println <| toString [CASES]

open Incidence.Stop
def checkStop (mode : Nat) :=
  let m := { market 1 with
    candidates := fun i =>
      if mode == 1 && i == none then [] else
      if mode == 2 && i == some 0 then [(some i,true)] else
      if mode == 3 && i == some 1 then [(some i,false)] else
      if mode == 3 && i == some 0 then [(some i,true)] else
      if mode == 4 then (market 1).candidates i ++ [(some i,false)]
      else (market 1).candidates i
    weight := fun x => if mode == 4 then 0 else x.2.toNat }
  let data := Cache.measuredBank (lift 1) m (ids 1)
  match chosen (lift 1) (base 1) m (ids 1), planned (lift 1) (base 1) m (ids 1) with
  | some s, some (out,k) =>
    let sites := none :: (ids 1).map some
    [budget (Cache.direct m data.1) s,k,data.2] ++
      (match out with
       | none => []
       | some (g,c) => c :: sites.map fun t => if (g t).1 == t then (g t).2.toNat else 2)
  | _,_ => []
#eval IO.println <| toString ((List.range 5).map checkStop)
open Incidence.Stop.Budget
#eval IO.println <| toString ([0,1,2].map fun d =>
  let m := sale 0 d
  let D := (erase 0 d).table m
  let old := ((base 1).traversal m.roots (order 0) (sites 0)).map fun s => (run D s).2
  match old, planned (erase 0 d) (base 1) m (order 0) with
  | some k, some (some (g,c),l) =>
    [k,l,c,((sites 0).all fun t => (g t).1 == t && (g t).2 == 0).toNat]
  | _,_ => [])
"""

cases = [
    ([5], [3, 1, 3]), ([3, 6, 5], [3, 1, 3]), ([15], [4, 4, 4, 1]),
    ([3, 5, 9], [0, 3, 2, 1]), ([3, 12], [2, 1, 2, 1]),
    ([15, 7, 3, 8], [2, 2, 2, 2]), ([], [0]),
]
calls = [f'inspectPlan {len(s)-1} {f} {s}' for f, s in cases]
with TemporaryDirectory() as tmp:
    src = Path(tmp) / 'Check.lean'
    src.write_text(LEAN.replace('CASES', ', '.join(calls)))
    out = check_output(['scripts/lean-dev', 'exec', 'lake', 'env', 'lean', src], text=True)
plans, purchases, family = map(literal_eval, out.splitlines())


def connected(vertices, edges):
    seen = {min(vertices)} if vertices else set()
    for _ in vertices:
        for pair in edges:
            if pair <= vertices and pair & seen:
                seen.update(pair)
    return seen == vertices


for (masks, sizes), (gain, cost, *links) in zip(cases, plans, strict=True):
    n = len(sizes)
    labels = set(range(n))
    fibres = [{i for i in labels if mask >> i & 1} for mask in masks]
    trees = [es for es in combinations(map(set, combinations(labels, 2)), n-1)
             if connected(labels, es)]
    chosen = tuple(set(divmod(k, n)) for k in links)
    assert len(chosen) == n-1 and connected(labels, chosen)

    def score(es):
        return (sum(pair <= f for pair in es for f in fibres),
                -sum(sizes[i]*sizes[j] for i, j in es))

    assert score(chosen) == (gain, -cost) == max(map(score, trees))
    target = sum(max(0, len(f)-1) for f in fibres)
    assert (gain == target) == all(connected(f, chosen) for f in fibres)
    if masks == [5]:
        assert cost == 12 and max(score(es)[1] for es in trees) == -6
    if masks == [3, 6, 5]:
        assert target - gain == 1

for mode, (budget, scans, starts, *result) in enumerate(purchases):
    rows = [[0, 1] for _ in range(3)]
    if mode == 1:
        rows[0] = []
    if mode in (2, 3):
        rows[1] = [1]
    if mode == 3:
        rows[2] = [0]
    if mode == 4:
        rows = [[0, 1, 0] for _ in rows]
    assert starts == sum(map(len, rows))
    assert budget == min(len(rows[i]) * (starts-len(rows[i])) for i in range(3))
    assert scans <= budget
    lawful = [(sum(g) if mode != 4 else 0, g) for g in product([0, 1], *rows)
              if len(set(g)) == 1]
    assert bool(lawful) == bool(result)
    if result:
        bill, *g = result
        assert (bill, tuple(g)) in lawful and bill == min(lawful)[0]
assert any(k < b for b, k, *_ in purchases)
assert family == [[d*d+d, 2*d, 0, 1] for d in range(2, 5)]
print(plans, purchases, family)
