"""Compare Lean's cut checker and cached buy with independent finite enumeration."""
import ast
from itertools import combinations, product
import subprocess
import tempfile

source = """
import CRT.Representations.Feedback.StopWidth
open Incidence Incidence.ChargedRunner Incidence.ChargedRunner.Cache

def q (extra : Bool) : ChargedRunner (Fin 5) Unit Unit Nat where
  see _ := ()
  step x _ := if x = 4 then none else
    some (1,if extra && (x == 0 || x == 2) then 3 else 4)

def links (n : Nat) (i j : Fin 3) :=
  decide (i < j) && n.testBit (i.val+j.val-1)

def cut (extra : Bool) (n : Nat) :=
  ((q extra).checkCuts (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin 5)) (links n)).toNat

def trial (n : Nat) : Nat :=
  let m := Stop.market 1
  let d := {m with
    candidates := fun i => (m.candidates i).filter fun x =>
      n.testBit (2*(i.map (fun j => j.val+1) |>.getD 0)+x.2.toNat)
    weight := fun x => if n.testBit 6 then 0 else x.2.toNat
    owner := fun t => t.getD (if n.testBit 7 then some 0 else none)}
  match buy (Stop.lift 1) d (Stop.ids 1) Stop.star (Stop.layout 1) with
  | none => 0
  | some (_,k) => k+1

#eval IO.println ((List.range 8).map (cut false))
#eval IO.println ((List.range 8).map (cut true))
#eval IO.println ((List.range 256).map trial)
#eval IO.println (((Stop.base 1).construct some (Stop.market 1).owner (Stop.ids 1)
  (none :: (Stop.ids 1).map some)).1.length)
"""
with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as file:
    file.write(source)
    file.flush()
    result = subprocess.run(["scripts/lean-dev", "exec", "lake", "env", "lean", file.name],
                            text=True, stdout=subprocess.PIPE, check=False)
    assert result.returncode == 0, result.stdout
    common, extra, costs, count = map(ast.literal_eval, result.stdout.splitlines())

edges = list(combinations(range(3), 2))


def connected(mask, vertices):
    seen = {min(vertices)}
    for _ in vertices:
        for bit, pair in enumerate(edges):
            if mask & (1 << bit) and set(pair) <= vertices and seen.intersection(pair):
                seen.update(pair)
    return seen == vertices


assert common == [connected(n, {0, 1, 2}) for n in range(8)]
assert extra == [common[n] and connected(n, {0, 2}) for n in range(8)]
assert common[5] and not extra[5] and count == 2
assert len(costs) == 256
for mask, observed in enumerate(costs):
    domains = [[c for c in range(2) if mask & (1 << (2*i+c))] for i in range(3)]
    scores = [1 + (0 if mask & 64 else sum(row) + row[0])
              for row in product(*domains) if len(set(row)) == 1]
    assert observed == min(scores, default=0), mask
print(sum(common), sum(extra), count, len(costs))
