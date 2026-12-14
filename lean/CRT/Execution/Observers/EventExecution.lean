module
public import CRT.Execution.Observers.EventObserver

/-!
# Running a transition system with a fuel bound

A successful step emits one event. The algorithm cannot read the observer
state. Compare the first component of `runObserved` with `runPlain` for
algorithm results and use `observation_eq_trace_fold` for the recorded result.
Fuel can run out before the algorithm halts.
-/

@[expose] public section

namespace Incidence.Instrumentation

/- Runners and correctness/independence proofs adapted from LeanAIseminar 534db0c.
   See docs/evidence/observer-sources.md for exact source blobs. -/
abbrev AlgorithmStep (S E : Type) :=
  Option (S × E)

def AlgorithmStep.event {S E : Type}
    (next : S) (e : E) : AlgorithmStep S E :=
  some (next, e)

/-- Resume with the supplied observer state. Pass `o.initial` for a fresh run.
A step returning `none` stops without emitting an event. -/
def runObserved {S E : Type}
    (step : S → AlgorithmStep S E)
    (o : EventObserver E) :
    Nat → S → o.State → S × o.State
  | 0, s, obs => (s, obs)
  | fuel + 1, s, obs =>
      match step s with
      | none => (s, obs)
      | some (next, e) =>
          runObserved step o fuel next
            (o.observe obs e)

/-- Discard the event component of each successful step. This specification
does not guarantee that the implementation avoids constructing payloads. -/
def runPlain {S E : Type}
    (step : S → AlgorithmStep S E) :
    Nat → S → S
  | 0, s => s
  | fuel + 1, s =>
      match step s with
      | none => s
      | some (next, _) =>
          runPlain step fuel next

theorem runObserved_correct
    {S E : Type}
    (step : S → AlgorithmStep S E)
    (o : EventObserver E)
    (fuel : Nat) (s : S) (obs : o.State) :
    (runObserved step o fuel s obs).1 =
      runPlain step fuel s := by
  induction fuel generalizing s obs with
  | zero =>
      rfl
  | succ k ih =>
      cases h : step s with
      | none =>
          simp [runObserved, runPlain, h]
      | some p =>
          rcases p with ⟨next, e⟩
          simpa [runObserved, runPlain, h] using
            ih next (o.observe obs e)

/-- Changing the observer or its incoming state leaves the algorithm state
unchanged for the same step, starting state and fuel. The recorded results
can differ, as can the cost of obtaining them. -/
theorem observerIndependent
    {S E : Type}
    (step : S → AlgorithmStep S E)
    (o₁ o₂ : EventObserver E)
    (fuel : Nat) (s : S)
    (obs₁ : o₁.State) (obs₂ : o₂.State) :
    (runObserved step o₁ fuel s obs₁).1 =
    (runObserved step o₂ fuel s obs₂).1 := by
  calc
    (runObserved step o₁ fuel s obs₁).1
        = runPlain step fuel s :=
          runObserved_correct step o₁ fuel s obs₁
    _ = (runObserved step o₂ fuel s obs₂).1 :=
          (runObserved_correct step o₂ fuel s obs₂).symm

/-- Both runs follow the same transitions whenever their observer states are related
and each event update preserves the relation. -/
theorem runObserved_simulate {S E : Type} (step : S → AlgorithmStep S E)
    (a b : EventObserver E) (rel : a.State → b.State → Prop)
    (update : ∀ x y e, rel x y → rel (a.observe x e) (b.observe y e))
    (fuel : Nat) (s : S) (x : a.State) (y : b.State) (h : rel x y) :
    (runObserved step a fuel s x).1 = (runObserved step b fuel s y).1 ∧
      rel (runObserved step a fuel s x).2 (runObserved step b fuel s y).2 := by
  induction fuel generalizing s x y with
  | zero => exact ⟨rfl, h⟩
  | succ fuel ih =>
    cases hs : step s with
    | none => simpa [runObserved, hs] using h
    | some pair =>
      obtain ⟨next, event⟩ := pair
      simpa [runObserved, hs] using ih next _ _ (update x y event h)

theorem runObserved_transport {S E : Type} (step : S → AlgorithmStep S E)
    {a b : EventObserver E} (f : EventObserver.Hom a b) (fuel : Nat) (s : S) (x : a.State) :
    let r := runObserved step a fuel s x
    (r.1, f.map r.2) = runObserved step b fuel s (f.map x) := by
  have h := runObserved_simulate step a b (fun x y => f.map x = y)
    (fun x y e h => (f.update x e).trans (congrArg (fun z => b.observe z e) h))
    fuel s x (f.map x) rfl
  exact Prod.ext h.1 h.2

theorem runObserved_product {S E : Type} (step : S → AlgorithmStep S E)
    (a b : EventObserver E) (fuel : Nat) (s : S) (x : a.State) (y : b.State) :
    runObserved step (a.product b) fuel s (x, y) =
      ((runObserved step a fuel s x).1,
        (runObserved step a fuel s x).2, (runObserved step b fuel s y).2) := by
  have hl := runObserved_transport step (a.productLeft b) fuel s (x, y)
  have hr := runObserved_transport step (a.productRight b) fuel s (x, y)
  exact Prod.ext (congrArg (Prod.fst : S × a.State → S) hl)
    (Prod.ext (congrArg (Prod.snd : S × a.State → a.State) hl) (congrArg (Prod.snd : S × b.State → b.State) hr))

/-- Online observation agrees with replay from an arbitrary incoming state. -/
theorem observation_eq_trace_fold {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (fuel : Nat) (s : S) (x : o.State) :
    (runObserved step o fuel s x).2 =
      (runObserved step (EventObserver.trace E) fuel s []).2.reverse.foldl o.observe x :=
  (runObserved_simulate step (EventObserver.trace E) o
    (fun es y => es.reverse.foldl o.observe x = y)
    (fun es _ e h => (o.replay_update x es e).trans (congrArg (fun z => o.observe z e) h))
    fuel s [] x rfl).2.symm

theorem runObserved_halted {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (s : S) (x : o.State) (h : step s = none) (fuel : Nat) :
    runObserved step o fuel s x = (s, x) := by
  cases fuel <;> simp [runObserved, h]

theorem runObserved_add {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (m n : Nat) (s : S) (x : o.State) :
    runObserved step o (m + n) s x =
      let r := runObserved step o m s x
      runObserved step o n r.1 r.2 := by
  induction m generalizing s x with
  | zero => simp [runObserved]
  | succ m ih =>
    cases h : step s with
    | none => simp [Nat.succ_add, runObserved, h, runObserved_halted step o s x h n]
    | some pair =>
      obtain ⟨next, event⟩ := pair
      simpa [Nat.succ_add, runObserved, h] using ih next (o.observe x event)

inductive StopReason where
  | halted
  | exhausted
  deriving DecidableEq, Repr

/-- Classify the endpoint with one additional call to the step function.
At exact fuel, an endpoint with no successor is classified as halted. The
probe consumes no transition fuel and sends no event to the observer. -/
def runClassified {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (fuel : Nat) (s : S) (x : o.State) : (S × o.State) × StopReason :=
  let r := runObserved step o fuel s x
  (r, if (step r.1).isNone then .halted else .exhausted)

theorem runClassified_halted_iff {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (fuel : Nat) (s : S) (x : o.State) :
    (runClassified step o fuel s x).2 = .halted ↔
      step (runObserved step o fuel s x).1 = none := by
  unfold runClassified
  cases h : step (runObserved step o fuel s x).1 <;> simp [h]

theorem runClassified_add {S E : Type} (step : S → AlgorithmStep S E)
    (o : EventObserver E) (m n : Nat) (s : S) (x : o.State) :
    runClassified step o (m + n) s x =
      let (r, reason) := runClassified step o m s x
      if reason = .halted then (r, reason) else runClassified step o n r.1 r.2 := by
  unfold runClassified
  rw [runObserved_add]
  cases h : step (runObserved step o m s x).1 with
  | none =>
    simp [h, runObserved_halted step o _ _ h]
  | some pair => simp [h]

theorem trace_length_bound {S E : Type} (step : S → AlgorithmStep S E)
    (fuel : Nat) (s : S) (events : List E) :
    (runObserved step (EventObserver.trace E) fuel s events).2.length ≤
      events.length + fuel := by
  induction fuel generalizing s events with
  | zero => simp [runObserved]
  | succ fuel ih =>
    cases h : step s with
    | none => simp [runObserved, h]
    | some pair =>
      obtain ⟨next, event⟩ := pair
      simpa [runObserved, h, Nat.add_right_comm, Nat.add_assoc] using ih next (event :: events)

/-- Count each successful transition once, independent of its payload. -/
abbrev transitionCount (E : Type) : EventObserver E := ⟨Nat, 0, fun n _ => n + 1⟩

theorem transitionCount_eq_length {S E : Type} (step : S → AlgorithmStep S E)
    (fuel : Nat) (s : S) (incoming : Nat) :
    (runObserved step (transitionCount E) fuel s incoming).2 =
      incoming + (runObserved step (EventObserver.trace E) fuel s []).2.length := by
  rw [observation_eq_trace_fold]
  generalize (runObserved step (EventObserver.trace E) fuel s []).2 = events
  have h (xs : List E) (count : Nat) :
      xs.foldl (transitionCount E).observe count = count + xs.length := by
    induction xs generalizing count with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons, ih]; simp [Nat.add_right_comm, Nat.add_assoc]
  rw [h, List.length_reverse]

theorem trace_short_implies_halted {S E : Type} (step : S → AlgorithmStep S E)
    (fuel : Nat) (s : S) (events : List E)
    (h : (runObserved step (EventObserver.trace E) fuel s events).2.length <
      events.length + fuel) :
    step (runObserved step (EventObserver.trace E) fuel s events).1 = none := by
  induction fuel generalizing s events with
  | zero => simp [runObserved] at h
  | succ fuel ih =>
    cases hs : step s with
    | none => simp [runObserved, hs]
    | some p =>
      obtain ⟨next, event⟩ := p
      simp only [runObserved, hs] at h ⊢
      apply ih next (event :: events)
      simpa [Nat.add_right_comm, Nat.add_assoc] using h

end Incidence.Instrumentation
