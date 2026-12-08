module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Incidence.Execution.Observers.EventErasureCost

@[expose] public section

namespace Incidence.BoundedTM0

open Turing
open Incidence.Instrumentation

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

open EventErasure

abbrev Packet := EventErasure.Packet (fun _ : Fin 3 => Int) (fun _ => Int)

/-- Tags distinguish left, right and write; payloads are displacement
and the destination head coordinate. -/
def program (m : Table q a) : Program (Config q a) (fun _ : Fin 3 => Int) (fun _ => Int) where
  next := next m
  kind := fun s t => if t.head < s.head then 0 else if s.head < t.head then 1 else 2
  first := fun _ s t => t.head - s.head
  second := fun _ _ t => t.head

def run (m : Table q a) (fuel : Nat) (s : Config q a) : Config q a :=
  StagedStep.runErased (next m) fuel s

def classify (m : Table q a) (fuel : Nat) (s : Config q a) : Status :=
  status m (run m fuel s)

theorem compiled_agrees (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (program m).compile need o fuel s x =
      runObserved (program m).full.step (o.project (EventErasure.Packet.project need)) fuel s x := by
  rw [Program.compile_correct, Program.run_correct]

/-- Legal runs are paths in the table semantics with their exact length.
The event list records each transition in execution order. -/
inductive Legal (m : Table q a) : Config q a → List Packet → Config q a → Prop
  | nil (s) : Legal m s [] s
  | cons {s t u events} (step : inspect m s = .inr action)
      (destination : t = advance s action) (rest : Legal m t events u) :
      Legal m s ((program m).full.emit s t :: events) u

theorem Legal.reaches {m : Table q a} {s t events} (h : Legal m s events t) :
    TM0.Reaches (mathlib m) s.relative t.relative := by
  induction h with
  | nil => exact Relation.ReflTransGen.refl
  | cons step destination rest ih =>
    apply Relation.ReflTransGen.head _ ih
    rw [← next_relative]
    simp [next, step, destination]

theorem observed_legal (m : Table q a) (fuel : Nat) (s : Config q a) :
    let result := runObserved (program m).full.step (EventObserver.trace Packet) fuel s []
    Legal m s result.2.reverse result.1 ∧ result.2.length ≤ fuel := by
  suffices h : ∀ (incoming : List Packet),
      let result := runObserved (program m).full.step (EventObserver.trace Packet) fuel s incoming
      ∃ events, Legal m s events result.1 ∧ events.length ≤ fuel ∧
        result.2.reverse = incoming.reverse ++ events by
    obtain ⟨events, legal, bound, ordered⟩ := h []
    simp only [List.reverse_nil, List.nil_append] at ordered
    dsimp only
    exact ⟨ordered.symm ▸ legal, by simpa only [← ordered, List.length_reverse] using bound⟩
  induction fuel generalizing s with
  | zero =>
    intro incoming
    exact ⟨[], .nil s, by simp, by simp [runObserved]⟩
  | succ fuel ih =>
    intro incoming
    cases h : inspect m s with
    | inl result =>
      have step : (program m).full.step s = none := by
        change (next m s).map _ = none
        simp [next, h]
      exact ⟨[], by simpa [runObserved, step] using Legal.nil (m := m) s,
        by simp, by simp [runObserved, step]⟩
    | inr action =>
      let t := advance s action
      let e := (program m).full.emit s t
      have step : (program m).full.step s = some (t, e) := by
        change (next m s).map _ = some (t, e)
        simp [next, h, t, e]
      obtain ⟨events, legal, bound, ordered⟩ := ih t (e :: incoming)
      refine ⟨e :: events, ?_, by simpa using Nat.succ_le_succ bound, ?_⟩
      · simpa [runObserved, step, EventObserver.trace] using Legal.cons h
          (rfl : t = advance s action) legal
      · simpa [runObserved, step, EventObserver.trace, List.append_assoc] using ordered

theorem Legal.run_eq {m : Table q a} {s t events} (h : Legal m s events t)
    (halt : (next m t).isSome = false) (fuel : Nat) (bound : events.length ≤ fuel) :
    run m fuel s = t := by
  induction h generalizing fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases he : next m s <;> simp_all [run, StagedStep.runErased]
  | cons step destination rest ih =>
    cases fuel with
    | zero => simp at bound
    | succ fuel =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at bound
      simpa [run, StagedStep.runErased, next, step, ← destination] using ih halt fuel bound

theorem accepts_iff (m : Table q a) (fuel : Nat) (s : Config q a) :
    classify m fuel s = .accepted ↔
      ∃ t events, Legal m s events t ∧ events.length ≤ fuel ∧ status m t = .accepted := by
  constructor
  · intro accepted
    have h := observed_legal m fuel s
    have state := StagedStep.runErased_correct (program m).full
      (EventObserver.trace Packet) fuel s []
    change run m fuel s = _ at state
    refine ⟨_, _, h.1, by simpa using h.2, ?_⟩
    rwa [← state]
  · rintro ⟨t, events, legal, bound, accepted⟩
    have halt : (next m t).isSome = false := by
      cases h : (next m t).isSome
      · rfl
      · have := (status_exhausted_iff m t).2 h
        simp_all
    simpa [classify, legal.run_eq halt fuel bound] using accepted

/-- The visited interval expands by at most one cell per successful step.
Outside that interval the initial tape is framed, including initialized input. -/
theorem Legal.window {m : Table q a} {s t events} (h : Legal m s events t) :
    (s.head - events.length ≤ t.head ∧ t.head ≤ s.head + events.length) ∧
    ∀ i : Int, i < s.head - events.length ∨ s.head + events.length < i →
      read t i = read s i := by
  induction h with
  | nil => simp
  | @cons action s t u events step destination rest ih =>
    have bounds := advance_head s action
    rw [← destination] at bounds
    simp only [List.length_cons, Int.natCast_succ]
    obtain ⟨⟨lower, upper⟩, frame⟩ := ih
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro i outside
    calc
      read u i = read t i := frame i (by omega)
      _ = read s i := destination ▸ advance_local s action i (by omega)

theorem initial_read_nat (input : List (Code a)) (n : Nat) :
    read (initial (q := q) input) n = input.getI n := by
  change (Tape.mk₁ input).nth ((n : Int) - 0) = _
  rw [Int.sub_zero]
  exact (Tape.mk'_nth_nat _ _ n).trans (ListBlank.nth_mk _ _)

theorem initial_read_left (input : List (Code a)) (n : Nat) :
    read (initial (q := q) input) (Int.negSucc n) = 0 := by
  change (Tape.mk₁ input).nth (Int.negSucc n - 0) = _
  rw [Int.sub_zero]
  exact ListBlank.nth_mk [] n

theorem window_at_horizon {m : Table q a} {input : List (Code a)} {events t}
    (h : Legal m (initial input) events t) (fuel : Nat) (bound : events.length ≤ fuel)
    (i : Int) (outside : i < -(fuel : Int) ∨ max 0 ((input.length : Int) - 1) + fuel < i) :
    read t i = read (initial (q := q) input) i := by
  apply h.window.2
  change i < 0 - (events.length : Int) ∨ 0 + (events.length : Int) < i
  have hb : (events.length : Int) ≤ fuel := by omega
  omega

theorem window_width (length fuel : Nat) :
    max 0 ((length : Int) - 1) + fuel - (-(fuel : Int)) + 1 =
      (max 1 length : Nat) + 2 * (fuel : Int) := by
  omega

theorem next_relative_iff (m : Table q a) (s : Config q a)
    (t : TM0.Cfg (Code a) (Code q)) :
    TM0.step (mathlib m) s.relative = some t ↔
      ∃ u, next m s = some u ∧ u.relative = t := by
  rw [← next_relative, Option.map_eq_some_iff]

def occurrences : Support 3 := fun _ => ⟨true, false, false⟩

def rightDisplacements : Support 3 := fun k => ⟨k == 1, true, false⟩

abbrev displacement : EventObserver Packet :=
  ⟨Int, 0, fun total packet => total + packet.first.getD 0⟩

theorem compiled_count (m : Table q a) (fuel : Nat) (s : Config q a) (incoming : Nat) :
    ((program m).compile occurrences (transitionCount Packet) fuel s incoming).2 =
      incoming + (runObserved (program m).full.step (EventObserver.trace Packet) fuel s []).2.length := by
  have factor : Factors occurrences (transitionCount Packet).observe
      (transitionCount Packet).observe := by
    intro x e
    rfl
  rw [Program.compile_factorised  _ _ 0 factor, transitionCount_eq_length]

theorem compiled_add (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel extra : Nat) (s : Config q a) (x : o.State) :
    (program m).compile need o (fuel + extra) s x =
      let result := (program m).compile need o fuel s x
      (program m).compile need o extra result.1 result.2 := by
  simp only [compiled_agrees, runObserved_add]

def weights : Weights (Config q a) 3 :=
  ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩

/-- The unprojected full path charges both producers and one update. -/
def runFullCosted (m : Table q a) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (Status × Config q a × o.State) × Cost :=
  let p := program m
  let (result, cost) := Program.runCosted p.next
    (fun s t => (some (p.full.emit s t), ⟨0, 0, 1, 2, 1, 1⟩))
    (fun x e => (o.observe x e, {})) fuel s x
  ((status m result.1, result), cost.add { tests := 1 })

theorem runFullCosted_result (m : Table q a) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (runFullCosted m o fuel s x).1 =
      let result := runObserved (program m).full.step o fuel s x
      (status m result.1, result) := by
  unfold runFullCosted
  dsimp only
  rw [Program.runCosted_result _ _ _ o.initial]
  have step_eq (s : Config q a) :
      ((program m).next s).map (fun t => (t, some ((program m).full.emit s t))) =
        ((program m).next s).map (fun t => (t, (program m).emit Support.full s t)) := by
    simp only [Program.emit, Support.full, Program.full, ↓reduceIte]
  simp_rw [step_eq]
  change (let result := (program m).run Support.full o fuel s x
          (status m result.1, result)) = _
  rw [Program.run_full]

theorem runFullCosted_charge (m : Table q a) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (runFullCosted m o fuel s x).2 =
      ((program m).fullCost weights fuel s).add { tests := 1 } := by
  unfold runFullCosted
  dsimp only
  rw [Program.runCosted_charge _ _ _ (fun _ => {}) (fun _ _ => rfl)]
  rfl

/-- The final status costs one additional table probe. It runs only the
lookup, including for a live state at the exact fuel boundary. -/
def runCompiled (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) : Status × Config q a × o.State :=
  let result := (program m).compile need o fuel s x
  (status m result.1, result)

theorem runCompiled_status (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (runCompiled m need o fuel s x).1 = classify m fuel s := by
  rw [runCompiled, Program.compile_correct, Program.run_state]
  rfl

def runCompiledCosted (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    (Status × Config q a × o.State) × Cost :=
  let (result, cost) := (program m).compileCosted need weights o fuel s x
  ((status m result.1, result), cost.add { tests := 1 })

theorem runCompiledCosted_eq (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    runCompiledCosted m need o fuel s x =
      (runCompiled m need o fuel s x, ((program m).compiledCost need weights fuel s).add
        { tests := 1 }) := by
  unfold runCompiledCosted
  rw [Program.compileCosted_eq]
  rfl

private theorem charge_counts (m : Table q a) (charge : Config q a → Config q a → Cost)
    (hc : ∀ s t, (charge s t).tests = 0 ∧ (charge s t).transitions = 0)
    (fuel : Nat) (s : Config q a) :
    let cost := Program.executionCost (next m) charge fuel s
    cost.transitions ≤ cost.tests ∧ cost.tests ≤ fuel ∧ cost.tests ≤ cost.transitions + 1 ∧
      ∀ incoming : Nat,
        (runObserved (program m).full.step (transitionCount Packet) fuel s incoming).2 =
          incoming + cost.transitions := by
  induction fuel generalizing s with
  | zero => simp [Program.executionCost, runObserved]
  | succ fuel ih =>
    cases h : next m s with
    | none =>
      have step : (program m).full.step s = none := by
        change (next m s).map _ = none
        simp [h]
      simp [Program.executionCost, runObserved, h, step]
    | some t =>
      have step : (program m).full.step s = some (t, (program m).full.emit s t) := by
        change (next m s).map _ = some _
        simp [h]
      have ⟨lower, upper, halt, count⟩ := ih t
      have ⟨test, transition⟩ := hc s t
      simp only [Program.executionCost, h, Cost.add, test, transition, Nat.zero_add]
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro incoming
      simpa [runObserved, step, transitionCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using count (incoming + 1)

private theorem compiled_cost_counts (m : Table q a) (need : Support 3)
    (fuel : Nat) (s : Config q a) :
    let cost := (program m).compiledCost need weights fuel s
    cost.transitions ≤ cost.tests ∧ cost.tests ≤ fuel ∧ cost.tests ≤ cost.transitions + 1 ∧
      ∀ incoming : Nat,
        (runObserved (program m).full.step (transitionCount Packet) fuel s incoming).2 =
          incoming + cost.transitions := by
  cases h : need.isEmpty with
  | true =>
    rw [Program.compiledCost_empty _ _ _ h]
    exact charge_counts m (fun _ _ => {}) (fun _ _ => ⟨rfl, rfl⟩) fuel s
  | false =>
    rw [Program.compiledCost_nonempty _ _ _ h]
    apply charge_counts
    intro s t
    unfold Mask.charge
    dsimp only
    split <;> exact ⟨rfl, rfl⟩

theorem compiled_probe_bound (m : Table q a) (need : Support 3) (o : EventObserver Packet)
    (fuel : Nat) (s : Config q a) (x : o.State) :
    let cost := (runCompiledCosted m need o fuel s x).2
    cost.transitions + 1 ≤ cost.tests ∧ cost.tests ≤ fuel + 1 ∧
      cost.tests ≤ cost.transitions + 2 := by
  rw [runCompiledCosted_eq]
  dsimp only [Cost.add]
  obtain ⟨lower, upper, halt, _⟩ := compiled_cost_counts m need fuel s
  omega

/-- The exact successful microstep count is the length of the chronological
legal trace from `observed_legal`, independently of the observer and support. -/
theorem compiled_transitions_eq_trace_length (m : Table q a) (need : Support 3)
    (o : EventObserver Packet) (fuel : Nat) (s : Config q a) (x : o.State) :
    (runCompiledCosted m need o fuel s x).2.transitions =
      (runObserved (program m).full.step (EventObserver.trace Packet) fuel s []).2.reverse.length := by
  have count := (compiled_cost_counts m need fuel s).2.2.2 0
  rw [transitionCount_eq_length] at count
  rw [runCompiledCosted_eq]
  simpa [Cost.add] using count.symm

theorem compiled_transitions_le_fuel (m : Table q a) (need : Support 3)
    (o : EventObserver Packet) (fuel : Nat) (s : Config q a) (x : o.State) :
    (runCompiledCosted m need o fuel s x).2.transitions ≤ fuel := by
  rw [compiled_transitions_eq_trace_length, List.length_reverse]
  exact (observed_legal m fuel s).2

theorem compiled_transitions_independent (m : Table q a) (need other : Support 3)
    (o p : EventObserver Packet) (fuel : Nat) (s : Config q a) (x : o.State) (y : p.State) :
    (runCompiledCosted m need o fuel s x).2.transitions =
      (runCompiledCosted m other p fuel s y).2.transitions := by
  simp only [compiled_transitions_eq_trace_length]

/-- Each test reads one state row and at most one symbol entry. Each successful
microstep performs one tape primitive. Under those unit charges the sum of
state reads, the symbol-read upper bound, and tape operations is at most
`3 * fuel + 2`, including the classification probe. -/
theorem compiled_lookup_tape_bound (m : Table q a) (need : Support 3)
    (o : EventObserver Packet) (fuel : Nat) (s : Config q a) (x : o.State) :
    let cost := (runCompiledCosted m need o fuel s x).2
    cost.tests + cost.tests + cost.transitions ≤ 3 * fuel + 2 := by
  have probes := (compiled_probe_bound m need o fuel s x).2.1
  have transitions := compiled_transitions_le_fuel m need o fuel s x
  dsimp only
  omega

end Incidence.BoundedTM0
