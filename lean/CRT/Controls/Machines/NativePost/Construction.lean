module

public import CRT.Machines.NativePost.ConstructionCost
public import CRT.Controls.Machines.NativePost.RequestFixtures
meta import CRT.Machines.NativePost.ConstructionCost
meta import CRT.Controls.Machines.NativePost.RequestFixtures
meta import CRT.Machines.NativePost.Reduction
meta import CRT.Machines.NativePost.Request
meta import CRT.Controls.Machines.NativePost.Fixtures
meta import CRT.Machines.NativePost.Bits

@[expose] public section

namespace NativePost.Request

def checkConstruction (label : String) (bits : List Bool) (valid : Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  let r := construct bits
  let outLen := r.output.map List.length
  let elapsed := (← IO.monoNanosNow) - start
  unless r.output.isSome == valid && r.output == reduce bits do
    throw (IO.userError s!"{label}: construction changed the accepted result")
  unless r.charge ≤ constructionBudget bits.length do
    throw (IO.userError s!"{label}: measured charge exceeded its envelope")
  if !valid && (r.graph != 0 || r.clauses != 0 || r.writing != 0) then
    throw (IO.userError s!"{label}: a rejected request reached construction")
  let summary := s!"{label} input {bits.length}, output {outLen}, parse {r.parsing}, graph {r.graph}"
  IO.println s!"{summary}, clauses {r.clauses}, write {r.writing}, total {r.charge}, µs {elapsed / 1000}"

#eval checkConstruction "immediate accept" (encode empty) true
#eval checkConstruction "revisit true at fuel 7"
  (encode (request Controls.revisit (fun _ : Fin 1 => true) 7)) true
#eval checkConstruction "revisit false at fuel 7"
  (encode (request Controls.revisit (fun _ : Fin 1 => false) 7)) true
#eval checkConstruction "revisit true at fuel 6"
  (encode (request Controls.revisit (fun _ : Fin 1 => true) 6)) true
#eval checkConstruction "missing transition" (encode (request Controls.revisit Fin.elim0 0)) true
#eval checkConstruction "writes false, true and blank" (encode (request Controls.writes Fin.elim0 3)) true
#eval checkConstruction "width 8" (encode (request Controls.immediate (fun _ : Fin 8 => true) 0)) true
#eval checkConstruction "width 32" (encode (request Controls.immediate (fun _ : Fin 32 => true) 0)) true
#eval checkConstruction "unsupported version" [true] false
#eval checkConstruction "trailing data" (encode empty ++ [false]) false
#eval checkConstruction "huge gamma count with short input" (false :: Bits.header (2^64)) false
#eval checkConstruction "unterminated long gamma" (List.replicate 128 false) false

end NativePost.Request
