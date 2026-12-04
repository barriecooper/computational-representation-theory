module

public import Incidence.NativePost.PostJoinIncidence
public import Incidence.NativePost.PostJoinCost
meta import Incidence.NativePost.PostJoin
meta import Incidence.NativePost.PostJoinCost
meta import Incidence.NativePost.PostNet
meta import Incidence.NativePost.PostEval

@[expose] public section

namespace NativePost.JoinControls

open Incidence.BooleanCircuit

def input : Net 1 where
  rows := #[.input 0]
  positive := by decide
  earlier i j hj := by
    have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (show i.val < 1 from i.isLt))
    subst i
    simp [Node.operands] at hj

def base : Net 1 := (input.emit (.not ⟨0, by decide⟩)).net

def left : base.Block 2 :=
  let gate := base.emit (.and ⟨1, by decide⟩ ⟨1, by decide⟩)
  let extra := gate.net.emit (.input 0)
  ⟨extra.net, Net.prefix_trans gate.extension extra.extension, fun _ => extra.keep (gate.output 0)⟩

def right : base.Block 3 :=
  let gate := base.emit (.or ⟨1, by decide⟩ ⟨1, by decide⟩)
  let tail := gate.net.emit (.not (gate.output 0))
  ⟨tail.net, Net.prefix_trans gate.extension tail.extension, fun i =>
    if i.val = 0 then tail.keep (gate.output 0) else tail.output 0⟩

def joined := left.join right

def run : IO Unit := do
  let outputs := List.ofFn fun i : Fin 5 => (joined.output i).val
  let values (bit : Bool) := List.ofFn fun i : Fin 5 => joined.net.assignment (fun _ => bit) (joined.output i)
  let operands := joined.net.storedWeight (fun row => row.operands.length)
  let gates := joined.net.storedWeight Net.gateWeight
  unless outputs == [2, 2, 4, 5, 5] && values false == [true, true, true, false, false] &&
      values true == [false, false, false, true, true] do
    throw (IO.userError "Joined named outputs or values differ")
  unless joined.net.rows.size == 6 && gates == 4 && operands == 6 &&
      left.net.rows.size + right.net.rows.size == 8 do
    throw (IO.userError "Joined stored counts differ")
  let noRight := left.join (Net.Block.empty base)
  let noLeft := (Net.Block.empty base).join right
  unless noRight.net.rows.size == left.net.rows.size &&
      noLeft.net.rows.size == right.net.rows.size &&
      (List.ofFn fun i => (noRight.output i).val) == [2, 2] &&
      (List.ofFn fun i => (noLeft.output i).val) == [2, 3, 3] do
    throw (IO.userError "Empty extension changed rows or outputs")
  let hidden : base.Block 0 := ⟨left.net, left.extension, Fin.elim0⟩
  let reverse := right.join left
  unless (hidden.join right).net.rows.size == 6 &&
      reverse.net.rows.size == joined.net.rows.size &&
      (List.ofFn fun i => (reverse.output i).val) == [2, 3, 3, 4, 4] do
    throw (IO.userError "Changing the output boundary or branch order changed the expected layout")
  IO.println s!"Shared join has {joined.net.rows.size} rows (8 with duplicate base), {gates} gates, {operands} operands. Outputs {outputs} have values {values false} on false and {values true} on true."

#eval run

end NativePost.JoinControls
