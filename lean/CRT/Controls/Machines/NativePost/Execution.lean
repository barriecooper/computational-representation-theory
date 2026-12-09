module

public import CRT.Controls.Machines.NativePost.Fixtures
public import CRT.Machines.NativePost.Encoding
public import CRT.Machines.NativePost.Eval
meta import CRT.Controls.Machines.NativePost.Fixtures
meta import CRT.Machines.NativePost.Encoding
meta import CRT.Machines.NativePost.Bits
meta import CRT.Machines.NativePost.Eval
meta import CRT.Machines.NativePost.Run
meta import CRT.Machines.NativePost.Layer
meta import CRT.Machines.NativePost.CNF
meta import CRT.Machines.NativePost.Net
meta import CRT.Machines.TM0.Trace
meta import CRT.Machines.TM0.Core

@[expose] public section

namespace NativePost.Controls

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

def report (label : String) (m : Table q 2) (x : Fin n → Bool) (f : Nat)
    (expected : Status) : IO Unit := do
  let start ← IO.monoNanosNow
  let I := initFrame n f q
  let F := unroll m (lower f) f I
  let D := decode F.net F.cells m
  let C := D.net.circuit (D.output (signalIndex q (statusBit 0)))
  let v := D.net.rows.size
  let cnf := fixed C x
  let clauses := cnf.clauses.size
  let literals := (cnf.clauses.toList.map CNF.Clause.size).sum
  let gates := D.net.rows.toList.countP Node.isGate
  let ports := (D.net.rows.toList.map fun row => row.operands.length).sum
  let inputRows := D.net.rows.toList.countP fun row => match row with
    | .input _ => true
    | _ => false
  let finish ← IO.monoNanosNow
  let bits := Bits.write cnf
  let bitCount := bits.length
  let serialized ← IO.monoNanosNow
  let assignment := D.net.assignment x
  let bs := (List.finRange 4).map fun j => assignment (D.output (signalIndex q (statusBit j)))
  let want := (List.finRange 4).map fun j => decide (statusIndex expected = j)
  unless bs == want do throw (IO.userError s!"{label}: expected {want}, found {bs}")
  IO.println s!"{label}: status={bs}, init={I.net.rows.size}, steps={F.net.rows.size - I.net.rows.size}, final={v - F.net.rows.size}, vertices={v}, stored noninput={v - inputRows}, nonleaf={gates}, operands={ports}, clauses={clauses}, literals={literals}, bits={bitCount}, construction+counts µs={(finish - start) / 1000}, serialization+length µs={(serialized - finish) / 1000}"

-- Each control evaluates the actual shared circuit through its named status wires.
#eval report "empty accept" immediate Fin.elim0 0 .accepted
#eval report "revisit true f=7" revisit (fun _ : Fin 1 => true) 7 .accepted
#eval report "revisit false f=7" revisit (fun _ : Fin 1 => false) 7 .rejected
#eval report "revisit true f=6" revisit (fun _ : Fin 1 => true) 6 .exhausted
#eval report "missing action" revisit Fin.elim0 0 .stuck
#eval report "writes false, true and blank" writes Fin.elim0 3 .accepted
#eval report "right move at cutoff boundary" right Fin.elim0 1 .accepted

-- Check the named tape and head outputs independently of the status wires.
def frameControls : IO Unit := do
  let tape := reached writes 0 3
  let center : Fin (width 0 3) := ⟨3, by decide⟩
  let result := tape.net.assignment Fin.elim0
  unless result (tape.cells (symbolBit center 0)) &&
      !result (tape.cells (symbolBit center 1)) &&
      !result (tape.cells (symbolBit center 2)) do
    throw (IO.userError "expected blank after the third write")
  let edge := reached right 0 1
  let head := edge.net.assignment Fin.elim0
  let last : Fin (width 0 1) := ⟨2, by decide⟩
  let origin : Fin (width 0 1) := ⟨1, by decide⟩
  unless head (edge.cells (headBit last)) && !head (edge.cells (headBit origin)) do
    throw (IO.userError "expected a single head at the right window edge")
  let left := reached revisit 1 1
  let head := left.net.assignment (fun _ : Fin 1 => true)
  let first : Fin (width 1 1) := ⟨0, by decide⟩
  let origin : Fin (width 1 1) := ⟨1, by decide⟩
  unless head (left.cells (headBit first)) && !head (left.cells (headBit origin)) do
    throw (IO.userError "expected a single head at the left window edge")

#eval frameControls

#guard (Bits.decode (generateBits immediate 0 0 Fin.elim0)).isSome

#print axioms local_controls

end NativePost.Controls
