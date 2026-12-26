"""From the repository root, after building JoinControls and Separator."""
import ast
import itertools
import subprocess
import tempfile

source = """
import CRT.Representations.Feedback.JoinControls
import CRT.Representations.Feedback.Separator
open Incidence.Join Incidence.Join.Controls

def trial (n : Nat) : List Nat :=
  let d : Input (Fin 3) Bool := {
    rows := fun i => [false,true].filter fun b => n.testBit (2*i.val+b.toNat)
    test := fun _ _ a b => n.testBit 6 || a == b
    price := fun i b => if n.testBit 7 then 0 else if b then i.val else 1 }
  let a := run d star
  let k := indexed d (fun _ _ b => if n.testBit 6 then false else b) d.test star
  let report := fun xs : List (Plan (Fin 3) Bool) =>
    match best xs with
    | none => []
    | some p => [p.bill,(p.pick 0).toNat,(p.pick 1).toNat,(p.pick 2).toNat]
  [n,a.2,k.2] ++ report a.1 ++ report k.1

#eval IO.println ((List.range 256).map trial)
#eval [(run binary (fan 3)).2,
  (indexed binary (fun _ _ _ => ()) (fun _ _ _ _ => true) (fan 3)).2]
#eval [outcome.map Prod.snd,wrong.map Prod.snd]
"""
with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as f:
    f.write(source)
    f.flush()
    raw = subprocess.check_output(
        ["scripts/lean-dev", "exec", "lake", "env", "lean", f.name], text=True)
data, counts = raw.split("[12, 6]")
assert counts.strip() == "[some 3, some 4]"
records = ast.literal_eval(data)
assert len(records) == 256
for n, scans, indexed, *reports in records:
    rows = [[b for b in range(2) if n & (1 << (2*i+b))] for i in range(3)]
    feasible = []
    for x in itertools.product(*rows):
        if n & 64 or len(set(x)) == 1:
            price = 0 if n & 128 else sum(i if b else 1 for i, b in enumerate(x))
            feasible.append([price, *x])
    assert reports == min(feasible, default=[]) * 2, (n, reports, feasible)
    assert indexed <= scans <= len(rows[0])*(len(rows[1])+len(rows[2]))
print("256 comparisons passed. Four binary bags: 16 assignments, 12 tests, 6 indexed.")
