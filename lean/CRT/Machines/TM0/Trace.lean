module

public import CRT.Machines.TM0.Core
public import CRT.Execution.Observers.EventErasure

@[expose] public section

namespace Incidence.BoundedTM0

open Turing
open Incidence.Instrumentation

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

end Incidence.BoundedTM0
