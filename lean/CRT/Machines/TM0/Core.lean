module

public import Mathlib.Computability.TuringMachine.PostTuringMachine

@[expose] public section

namespace Incidence.BoundedTM0

open Turing

abbrev Code (n : Nat) := Fin (n + 1)
abbrev Action (q a : Nat) := Code q × TM0.Stmt (Code a)

/-- A terminal row takes precedence over all symbol-dependent transitions.
The vector dimensions and finite codes enforce well-formedness by construction. -/
inductive Row (q a : Nat)
  | accept
  | reject
  | active (entries : Vector (Option (Action q a)) (a + 1))

abbrev Table (q a : Nat) := Vector (Row q a) (q + 1)

inductive Status
  | accepted | rejected | stuck | exhausted
  deriving BEq, DecidableEq, Repr

structure Config (q a : Nat) where
  relative : TM0.Cfg (Code a) (Code q)
  head : Int

/-- State code zero starts, symbol code zero is blank, and the input is
already encoded in symbol codes, beginning at absolute cell zero. -/
def initial (input : List (Code a)) : Config q a :=
  ⟨TM0.init input, 0⟩

def read (s : Config q a) (i : Int) : Code a :=
  s.relative.Tape.nth (i - s.head)

def lookup (m : Table q a) (state : Code q) (symbol : Code a) :
    Status ⊕ Action q a :=
  match m[state.val] with
  | .accept => .inl .accepted
  | .reject => .inl .rejected
  | .active entries =>
    match entries[symbol.val] with
    | none => .inl .stuck
    | some action => .inr action

def mathlib (m : Table q a) : TM0.Machine (Code a) (Code q) :=
  fun state symbol => match lookup m state symbol with
    | .inl _ => none
    | .inr action => some action

def inspect (m : Table q a) (s : Config q a) : Status ⊕ Action q a :=
  lookup m s.relative.q s.relative.Tape.head

def status (m : Table q a) (s : Config q a) : Status :=
  match inspect m s with
  | .inl result => result
  | .inr _ => .exhausted

def advance (s : Config q a) (action : Action q a) : Config q a :=
  match action with
  | (state, .write symbol) => ⟨⟨state, s.relative.Tape.write symbol⟩, s.head⟩
  | (state, .move .left) => ⟨⟨state, s.relative.Tape.move .left⟩, s.head - 1⟩
  | (state, .move .right) => ⟨⟨state, s.relative.Tape.move .right⟩, s.head + 1⟩

def next (m : Table q a) (s : Config q a) : Option (Config q a) :=
  match inspect m s with
  | .inl _ => none
  | .inr action => some (advance s action)

@[simp] theorem initial_relative (input : List (Code a)) :
    (initial (q := q) input).relative = TM0.init input := rfl

theorem next_relative (m : Table q a) (s : Config q a) :
    (next m s).map Config.relative = TM0.step (mathlib m) s.relative := by
  change _ = (mathlib m s.relative.q s.relative.Tape.head).map _
  unfold mathlib next inspect
  cases lookup m s.relative.q s.relative.Tape.head
  · rfl
  · rename_i action
    obtain ⟨state, stmt⟩ := action
    cases stmt with
    | write => rfl
    | move dir => cases dir <;> rfl

theorem next_none_iff (m : Table q a) (s : Config q a) :
    next m s = none ↔ TM0.step (mathlib m) s.relative = none := by
  rw [← next_relative]
  cases next m s <;> simp

theorem status_exhausted_iff (m : Table q a) (s : Config q a) :
    status m s = .exhausted ↔ (next m s).isSome = true := by
  unfold status next inspect lookup
  cases m[s.relative.q.val] with
  | accept => simp
  | reject => simp
  | active entries => cases h : entries[s.relative.Tape.head.val] <;> simp [h]

theorem advance_local (s : Config q a) (action : Action q a) (i : Int)
    (hi : i ≠ s.head) : read (advance s action) i = read s i := by
  obtain ⟨state, stmt⟩ := action
  cases stmt with
  | write symbol =>
    simp [advance, read, Tape.write_nth, show i - s.head ≠ 0 by omega]
  | move dir =>
    cases dir
    · simp only [advance, read, Tape.move_left_nth]
      congr 1
      omega
    · simp only [advance, read, Tape.move_right_nth]
      congr 1
      omega

theorem advance_head (s : Config q a) (action : Action q a) :
    s.head - 1 ≤ (advance s action).head ∧ (advance s action).head ≤ s.head + 1 := by
  obtain ⟨state, stmt⟩ := action
  cases stmt with
  | write => simp [advance]; omega
  | move dir => cases dir <;> simp [advance] <;> omega

theorem next_relative_iff (m : Table q a) (s : Config q a)
    (t : TM0.Cfg (Code a) (Code q)) :
    TM0.step (mathlib m) s.relative = some t ↔
      ∃ u, next m s = some u ∧ u.relative = t := by
  rw [← next_relative, Option.map_eq_some_iff]

end Incidence.BoundedTM0
