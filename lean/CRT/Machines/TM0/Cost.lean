module

public import CRT.Machines.TM0.Trace
public import CRT.Execution.Observers.EventErasureCost

@[expose] public section

namespace Incidence.BoundedTM0

open Turing
open Incidence.Instrumentation
open EventErasure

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
