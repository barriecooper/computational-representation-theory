import WritableTransport
import Mathlib.Logic.Equiv.Fin.Basic

namespace ControlTable

open Incidence.BoundedTM0 WritableTransport

abbrev controlCount (q f : Nat) : Nat := (q + 1) * (f + 1) + 2

/-- Local state first, fuel second, then the two administrative states. -/
def controlIndex (q f : Nat) : Control q f ≃ Fin (controlCount q f) :=
  (Equiv.sumCongr finProdFinEquiv finTwoEquiv.symm).trans finSumFinEquiv

/-- Stable finite records for one work tape. A missing write differs from writing blank. -/
structure ActionCode (s : Nat) where
  inputMove : SignType
  write : Option (Code 2)
  workMove : SignType
  output : Option Bool
  next : Option (Fin s)

def encodeAction (a : Turing.Action 1 Bool (Control q f)) : ActionCode (controlCount q f) :=
  ⟨a.inputTape, (a.workTapes 0).1.map decode, (a.workTapes 0).2, a.output,
    a.state.map (controlIndex q f)⟩

def decodeAction (a : ActionCode (controlCount q f)) : Turing.Action 1 Bool (Control q f) :=
  ⟨a.inputMove, fun _ => (a.write.map symbol, a.workMove), a.output,
    a.next.map (controlIndex q f).symm⟩

theorem decode_encodeAction (a : Turing.Action 1 Bool (Control q f)) :
    decodeAction (encodeAction a) = a := by
  rcases a with ⟨input, work, output, next⟩
  have hw : (fun _ : Fin 1 => ((work 0).1, (work 0).2)) = work := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
  have hwrite : ((work 0).1.map decode).map symbol = (work 0).1 := by
    cases (work 0).1 <;> simp
  have hstate : (next.map (controlIndex q f)).map (controlIndex q f).symm = next := by
    cases next <;> simp
  simp only [encodeAction, decodeAction, hwrite, hstate, hw]

/-- Row order is control, input symbol, work symbol, with the last index varying fastest. -/
def rowIndex (q f : Nat) :
    (Fin (controlCount q f) × Code 2) × Code 2 ≃ Fin (controlCount q f * 3 * 3) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def transitionTable (m : Table q 2) (f : Nat) :
    Vector (ActionCode (controlCount q f)) (controlCount q f * 3 * 3) :=
  Vector.ofFn fun index =>
    let ((state, input), work) := (rowIndex q f).symm index
    encodeAction (transition m ((controlIndex q f).symm state) (symbol input) fun _ => symbol work)

theorem transitionTable_lookup (m : Table q 2) (f : Nat) (s : Control q f)
    (input : Option Bool) (work : Fin 1 → Option Bool) :
    decodeAction ((transitionTable m f)[(rowIndex q f
      ((controlIndex q f s, decode input), decode (work 0))).val]) =
      transition m s input work := by
  have hw : (fun _ : Fin 1 => work 0) = work := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
  simp [transitionTable, decode_encodeAction, hw]

/-- Enumerating the records applies the encoded transition once at each mixed-radix index. -/
theorem transitionTable_toList (m : Table q 2) (f : Nat) :
    (transitionTable m f).toList =
      List.ofFn (fun index : Fin (controlCount q f * 3 * 3) =>
        let ((state, input), work) := (rowIndex q f).symm index
        encodeAction (transition m ((controlIndex q f).symm state)
          (symbol input) fun _ => symbol work)) := by
  exact Vector.toList_ofFn

theorem transitionTable_length (m : Table q 2) (f : Nat) :
    (transitionTable m f).toList.length = 9 * controlCount q f := by
  simp only [Vector.length_toList]
  omega

example :
    (transitionTable (#v[.accept] : Table 0 2) 0).toList.length = 27 := by decide

#print axioms finProdFinEquiv
#print axioms finSumFinEquiv
#print axioms finTwoEquiv
#print axioms controlIndex
#print axioms encodeAction
#print axioms decodeAction
#print axioms decode_encodeAction
#print axioms rowIndex
#print axioms transitionTable
#print axioms transitionTable_lookup
#print axioms transitionTable_toList
#print axioms transitionTable_length

end ControlTable
