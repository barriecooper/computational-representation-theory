module

public import Incidence.NativePost.PostEncoding
public import Incidence.NativePost.PostEval
meta import Incidence.NativePost.PostEncoding
meta import Incidence.NativePost.PostBits
meta import Incidence.NativePost.PostEval
meta import Incidence.NativePost.PostRun
meta import Incidence.NativePost.PostLayer
meta import Incidence.NativePost.PostCNF
meta import Incidence.NativePost.PostNet
meta import Incidence.BoundedTM0

@[expose] public section

namespace NativePost.Controls

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

/-- The same nine typed rows as the accepted Frontier control in
WritableTransport.revisit. Only the transition data are restated here. -/
def revisit : Table 8 2 :=
  #v[.active #v[none, some (8, .move .left), some (1, .move .left)],
     .active #v[some (2, .write 2), none, none],
     .active #v[none, none, some (3, .move .right)],
     .active #v[none, none, some (4, .move .left)],
     .active #v[none, none, some (5, .move .right)],
     .active #v[none, none, some (6, .move .right)],
     .active #v[some (7, .move .right), none, none],
     .accept, .reject]

def immediate : Table 0 2 := #v[.accept]

def writes : Table 3 2 :=
  #v[.active #v[some (1, .write 1), some (1, .write 1), some (1, .write 1)],
     .active #v[none, some (2, .write 2), none],
     .active #v[none, none, some (3, .write 0)],
     .accept]

def right : Table 1 2 :=
  #v[.active #v[some (1, .move .right), none, none], .accept]

theorem local_controls :
    classify revisit 7 (initial (word (fun _ : Fin 1 => true))) = .accepted ∧
    classify revisit 7 (initial (word (fun _ : Fin 1 => false))) = .rejected ∧
    classify revisit 6 (initial (word (fun _ : Fin 1 => true))) = .exhausted ∧
    classify revisit 0 (initial (word Fin.elim0)) = .stuck ∧
    classify immediate 0 (initial (word Fin.elim0)) = .accepted ∧
    classify writes 3 (initial (word Fin.elim0)) = .accepted ∧
    (run right 1 (initial (word Fin.elim0))).head = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
