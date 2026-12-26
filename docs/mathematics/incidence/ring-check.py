"""Run from the repository root after building RingParity. Standard library only."""
import ast
import itertools
import pathlib
import subprocess
import tempfile

LEAN = """import CRT.Representations.Feedback.RingParity
open Incidence Incidence.RingFan Incidence.ChargedRunner.Cache
open Incidence.ChargedRunner
def loopRunner (toggle : Bool) : ChargedRunner Bool Bool Unit Nat where
  see _ := ()
  step x _ := some (1,x ^^ toggle)
def loopMarket (allow : Bool) : Market Unit Bool Unit where
  project _ := ()
  roots _ := ()
  candidates _ := [false,true]
  states := [false,true]
  eligible _ := allow
  owner _ := ()
  weight _ := 0
#guard (localRows (loopRunner true) (loopMarket true) ()).isEmpty
#guard (localRows (loopRunner false) (loopMarket false) ()).isEmpty
#guard (localRows (loopRunner false) (loopMarket true) ()).length == 2
def trial (n mask mode : Nat) :=
  let tw := fun i => mask.testBit i
  let m := { market n with
    candidates := fun i => if mode == 3 && i.val == 1 then [] else (market n).candidates i
    weight := fun x => match mode with
      | 1 => 0
      | 2 => (x.1.1.val + x.1.2.toNat + 3*x.2.toNat) % 5
      | _ => (market n).weight x }
  let p := problem (lift n tw) m (ids n) adjacent
  let scans := (Join.run (Bags.input p (fan n)) (path n n)).2
  match buy (lift n tw) m (ids n) adjacent (fan n) with
  | none => [scans]
  | some (g,c) => scans :: c :: ((ids n).flatMap fun i =>
      [false,true].map fun t => let x := g (i,t)
                                4*x.1.1.val + 2*x.1.2.toNat + x.2.toNat)
#eval IO.println <| toString <| (List.range 5).flatMap fun n =>
  (List.range (2^(n+3))).flatMap fun mask =>
    (List.range 4).map fun mode => trial n mask mode
"""


def check(n, mask, mode, output):
    # Enumerate root choices. Left transitions force every terminal.
    solutions = {}
    for bits in itertools.product(range(2), repeat=n):
        if mode == 3 or any(bits[(i+1) % n] != (b ^ ((mask >> i) & 1))
                            for i, b in enumerate(bits)):
            continue
        states = tuple(4*i + 2*t + b for i, b in enumerate(bits) for t in range(2))
        costs = [sum(bits), 0, sum((i+t+3*b) % 5 for i, b in enumerate(bits)
                                   for t in range(2))]
        solutions[states] = costs[mode]
    assert len(solutions) == (0 if mode == 3 or mask.bit_count() % 2 else 2)
    if solutions:
        assert solutions[tuple(output[2:])] == output[1] == min(solutions.values())
    else:
        assert len(output) == 1
    if mode != 3:
        assert output[0] == (0 if n == 3 else 4 + 8*(n-4))


with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp).resolve() / "Replay.lean"
    path.write_text(LEAN)
    result = subprocess.check_output(["scripts/lean-dev", "exec", "lake", "env",
                                      "lean", str(path)], text=True)
    cases = [(n, mask, mode) for n in range(3, 8)
             for mask in range(1 << n) for mode in range(4)]
    for args, output in zip(cases, ast.literal_eval(result), strict=True):
        check(*args, output)
    print(len(cases), "ring cases passed")
