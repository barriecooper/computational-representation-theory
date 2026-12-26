"""Independent small tree and purchase oracles. Python 3.10+, repository root."""
from ast import literal_eval
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

LEAN = """import CRT.Representations.Feedback.RingRefusal
import CRT.Representations.Feedback.PathPurchase
open Incidence Incidence.Ears Incidence.ChargedRunner
def inspectCase (masks : List Nat) :=
  let z := recognise (fun (i t : Nat) => t.testBit i) masks [0,1,2,3]
  let es := match rebuild z.1 with
    | none => []
    | some s => (pairs [0,1,2,3]).filterMap fun p =>
        if linksOf s p.1 p.2 then some (4*p.1+p.2) else none
  [es,residual z.1,[z.2]]
#eval IO.println <| toString <| cases411.map inspectCase

open Incidence.SharedPath
def costCase (n mode : Nat) :=
  let m := { market n with
    candidates := fun i => if mode == 2 && i.val == 1 then [] else (market n).candidates i
    weight := fun x => if mode == 1 then 0 else if mode == 3 then
      (!x.2).toNat else x.2.toNat }
  let probes := ((base n).discover m.roots (ids n) (states n)).2.2
  match automatic (lift n) (base n) m (ids n) (states n) with
  | none => []
  | some none => [probes]
  | some (some (g,c)) => probes :: c :: ((states n).map fun t =>
      if (g t).1 == t then (g t).2.toNat else 2)
#eval IO.println <| toString <| [0,1].flatMap fun n => (List.range 4).map (costCase n)
#eval IO.println <| toString <| [0,1].map fun n =>
  (automatic (RingFan.lift n (fun _ => false)) (RingFan.base n) (RingFan.market n)
    (RingFan.ids n) (RingFan.targets n)).isNone.toNat
"""


def connected(vertices, edges):
    if not vertices:
        return True
    seen = {min(vertices)}
    for _ in vertices:
        for i, j in edges:
            if {i, j} <= vertices and {i, j} & seen:
                seen.update((i, j))
    return seen == vertices


labels = set(range(4))
trees = [set(es) for es in combinations(combinations(sorted(labels), 2), 3)
         if connected(labels, es)]
assert len(trees) == 16
# Every triple of distinct fibres, plus repeated and absent fibres.
cases = [list(t) for t in combinations(range(16), 3)] + [[15, 15], [], [3, 6, 5, 8]]
with TemporaryDirectory() as tmp:
    source = Path(tmp).resolve() / "Replay.lean"
    source.write_text(LEAN.replace("cases411", f"({cases} : List (List Nat))"))
    result = check_output(["scripts/lean-dev", "exec", "lake", "env", "lean", str(source)],
                          text=True)
    runs, costs, rings = map(literal_eval, result.splitlines())

success = 0
for masks, (links, residual, count) in zip(cases, runs, strict=True):
    fibres = [{i for i in labels if mask >> i & 1} for mask in masks]
    valid = [tree for tree in trees if all(connected(f, tree) for f in fibres)]
    assert bool(links) == bool(valid)
    assert count[0] <= 4**3
    if valid:
        assert len(links) == 3 and len(residual) == 1
        assert {tuple(sorted(divmod(x, 4))) for x in links} in valid
        success += 1
    else:
        rem = set(residual)
        assert len(rem) >= 2
        for j in rem:
            for i in rem - {j}:
                assert any(j in f and i not in f and (f & rem) - {j} for f in fibres)
assert runs[-1][1] == [0, 1, 2]  # isolated fourth label deleted before getting stuck
assert rings == [1, 1]
for (r, mode), out in zip(product((3, 4), range(4)), costs, strict=True):
    feasible = {}
    for bits in product(range(2), repeat=r):
        if mode == 2:
            continue
        # Force endpoints independently, checking every collision.
        writes = [(i, bits[i]) for i in range(r)]
        writes += [(r+j, bits[i]) for i in range(r) for j in range(r)]
        writes += [(2*r+j, bits[i]) for j in range(r-1) for i in (j, j+1)]
        table = dict(writes)
        if all(table[t] == b for t, b in writes):
            values = tuple(table[t] for t in range(3*r-1))
            feasible[values] = sum(0 if mode == 1 else b ^ (mode == 3) for b in values)
    assert out[0] == 2*(r-1)+1
    if feasible:
        assert feasible[tuple(out[2:])] == out[1] == min(feasible.values())
    else:
        assert len(out) == 1
print(success, "supported,", len(cases)-success, "stuck,", len(costs), "purchases,",
      len(rings), "ring rejections")
