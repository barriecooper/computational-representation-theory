module

public import CRT.Machines.NativePost.ChargedReduction
public import CRT.Controls.Machines.NativePost.RequestFixtures
public import CRT.Machines.NativePost.Eval
meta import CRT.Machines.NativePost.Eval
meta import CRT.Machines.NativePost.ChargedReduction
meta import CRT.Machines.NativePost.CNFCost
meta import CRT.Machines.NativePost.WriteCost
meta import CRT.Controls.Machines.NativePost.RequestFixtures
meta import CRT.Controls.Machines.NativePost.Fixtures
meta import CRT.Machines.NativePost.Reduction
meta import CRT.Machines.NativePost.Request
meta import CRT.Machines.NativePost.Bits
meta import CRT.Machines.NativePost.Run
meta import CRT.Execution.Observers.EventObserver

@[expose] public section

namespace NativePost.Request

open Incidence.BoundedTM0 Incidence.Instrumentation

-- Version, incomplete gamma, incomplete row, reserved row, and reserved action.
#guard (decode [true]).isNone
#guard (decode [false, false, true]).isNone
#guard (decode [false, true, false]).isNone
#guard (decode [false, true, true, true, false, false]).isNone
#guard (readStmt [true, true]).isNone
-- Write code 3 and a two-bit destination 3 for a table with three states.
#guard (readStmt [true, false, true, true]).isNone
#guard (readEntry 2 [true, true, true, false, false]).isNone
#guard (decode ((encode empty).take ((encode empty).length - 1))).isNone
#guard (reduce (encode empty ++ [false])).isNone
#guard (reduceObserved CNFCost.counter WriteCost.counter (encode empty ++ [false])).isNone

def check (label : String) (r : Input) (expected : Status) : IO Unit := do
  let input := encode r
  let start ← IO.monoNanosNow
  let some out := reduceObserved CNFCost.counter WriteCost.counter input
    | throw (IO.userError s!"{label}: rejected a valid request")
  let length := out.bits.length
  let finish ← IO.monoNanosNow
  unless some out.bits == reduce input do
    throw (IO.userError s!"{label}: observed worker changed the bitstring")
  let d := final r.table r.n r.fuel
  let assignment := d.net.assignment r.word
  let tags := (List.finRange 4).map fun i => assignment (d.output (signalIndex r.q (statusBit i)))
  let wanted := (List.finRange 4).map fun i => decide (statusIndex expected = i)
  unless tags == wanted do
    throw (IO.userError s!"{label}: expected {wanted}, found {tags}")
  IO.println s!"{label}: input={input.length}, output={length}, CNF charge={out.cnf}, writer charge={out.writer}, encoded reduction and length µs={(finish - start) / 1000}"

#eval check "empty accept" empty .accepted
#eval check "revisit accepts" (request Controls.revisit (fun _ : Fin 1 => true) 7) .accepted
#eval check "revisit rejects" (request Controls.revisit (fun _ : Fin 1 => false) 7) .rejected
#eval check "revisit exhausted" (request Controls.revisit (fun _ : Fin 1 => true) 6) .exhausted
#eval check "missing action" (request Controls.revisit Fin.elim0 0) .stuck
#eval check "writes false, true, blank" (request Controls.writes Fin.elim0 3) .accepted
#eval check "right edge" (request Controls.right Fin.elim0 1) .accepted
#eval check "symbolic width 8" (request Controls.immediate (fun _ : Fin 8 => true) 0) .accepted
#eval check "symbolic width 32" (request Controls.immediate (fun _ : Fin 32 => true) 0) .accepted
#guard ((reduce (encode empty)).bind Bits.decode).isSome
#guard (reduceObserved (EventObserver.noOp CNFCost.Event) (EventObserver.noOp WriteCost.Event)
  (encode empty)).map Observed.bits == reduce (encode empty)

end NativePost.Request
