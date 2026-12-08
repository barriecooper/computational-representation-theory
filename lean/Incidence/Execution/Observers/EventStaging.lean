module

public import Incidence.Execution.Observers.EventExecution

@[expose] public section

namespace Incidence.Instrumentation

/-- A mathematical step with a pure instrumentation function that runs only
after a successor is selected. -/
structure StagedStep (S E : Type) where
  next : S → Option S
  emit : S → S → E

namespace StagedStep

def step (p : StagedStep S E) (s : S) : AlgorithmStep S E :=
  (p.next s).map (fun t => (t, p.emit s t))

/-- Static witness for a smaller emitter that can compute an optional event
directly from the transition endpoints. -/
structure Projection (p : StagedStep S E) (project : E → Option F) where
  emit : S → S → Option F
  correct : ∀ s t, p.next s = some t → emit s t = project (p.emit s t)

def Projection.identity (p : StagedStep S E) : Projection p some :=
  ⟨fun s t => some (p.emit s t), fun _ _ _ => rfl⟩

def Projection.empty (p : StagedStep S E) : Projection p (fun _ => (none : Option Empty)) :=
  ⟨fun _ _ => none, fun _ _ _ => rfl⟩

def Projection.comp {p : StagedStep S E} {project : E → Option F}
    (w : Projection p project) (q : F → Option G) :
    Projection p (fun e => (project e).bind q) :=
  ⟨fun s t => (w.emit s t).bind q, fun s t h => congrArg (·.bind q) (w.correct s t h)⟩

def Projection.step {p : StagedStep S E} {project : E → Option F}
    (w : Projection p project) (s : S) : AlgorithmStep S (Option F) :=
  (p.next s).map (fun t => (t, w.emit s t))

theorem Projection.correct_run {p : StagedStep S E} {project : E → Option F}
    (w : Projection p project) (o : EventObserver F) (fuel : Nat) (s : S) (x : o.State) :
    runObserved w.step (o.project id) fuel s x =
      runObserved p.step (o.project project) fuel s x := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    cases h : p.next s with
    | none => simp [runObserved, Projection.step, StagedStep.step, h]
    | some t =>
      cases hp : project (p.emit s t) with
      | none =>
        simpa [runObserved, Projection.step, StagedStep.step, h, w.correct s t h, hp] using ih t x
      | some e =>
        simpa [runObserved, Projection.step, StagedStep.step, h, w.correct s t h, hp] using
          ih t (o.observe x e)

/-- Complete erasure consumes only the mathematical transition. -/
def runErased (next : S → Option S) : Nat → S → S
  | 0, s => s
  | fuel + 1, s =>
    match next s with
    | none => s
    | some t => runErased next fuel t

theorem runErased_correct (p : StagedStep S E) (o : EventObserver E) (fuel : Nat) (s : S)
    (x : o.State) : runErased p.next fuel s = (runObserved p.step o fuel s x).1 := by
  induction fuel generalizing s x with
  | zero => rfl
  | succ fuel ih =>
    cases h : p.next s with
    | none => simp [runErased, runObserved, step, h]
    | some t => simpa [runErased, runObserved, step, h] using ih t (o.observe x (p.emit s t))

end StagedStep
end Incidence.Instrumentation
