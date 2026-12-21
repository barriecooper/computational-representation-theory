module

public import CRT.Execution.Observers.EventExecution
public import Mathlib.Logic.Equiv.Defs

/-!
# Delayed execution as a path of witnesses

A tick consumes an input, emits an output and hands its successor state to
the next tick. Split a path with `Trajectory.splitEquiv` to retain the
intermediate state and both histories. A deterministic run fixes the output
list but mapping a richer witness to it can erase occurrence tags.
-/

@[expose] public section

namespace Incidence.Delayed

universe u v w x

/-- A finite chain retaining the witness for every step. The successor state
of one copy is the input state of the next. An empty chain equates endpoints. -/
def Trajectory {I : Type u} {S : Type v} {O : Type w}
    (Witness : I → S → S → O → Type x) : List I → S → S → Type (max v w x)
  | [], s, t => ULift.{max v w x} (PLift (s = t))
  | i :: inputs, s, t => Σ next, Σ output, Witness i s next output × Trajectory Witness inputs next t

namespace Trajectory

variable {I : Type u} {S : Type v} {O : Type w}
  {W : I → S → S → O → Type x}

/-- Read emitted outputs in chronological order, forgetting the tick witnesses. -/
def outputs : {inputs : List I} → {s t : S} → Trajectory W inputs s t → List O
  | [], _, _, _ => []
  | _ :: _, _, _, ⟨_, output, _, rest⟩ => output :: outputs rest

@[simp] theorem outputs_length {inputs : List I} {s t : S}
    (r : Trajectory W inputs s t) : r.outputs.length = inputs.length := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i inputs ih =>
    obtain ⟨next, output, w, rest⟩ := r
    simp only [outputs, List.length_cons, ih]

/-- Concatenate complete histories with the same state at the join. -/
def append : {xs ys : List I} → {s m t : S} →
    Trajectory W xs s m → Trajectory W ys m t → Trajectory W (xs ++ ys) s t
  | [], _, _, _, _, h, r => h.down.down.symm ▸ r
  | _ :: _, _, _, _, _, ⟨next, output, w, rest⟩, r =>
      ⟨next, output, w, append rest r⟩

/-- Restrict after the given input prefix and expose the intermediate state. -/
def split (xs : List I) {ys : List I} {s t : S}
    (r : Trajectory W (xs ++ ys) s t) :
    Σ m, Trajectory W xs s m × Trajectory W ys m t :=
  match xs with
  | [] => ⟨s, ⟨⟨rfl⟩⟩, r⟩
  | _ :: tail =>
    let ⟨next, output, w, rest⟩ := r
    let ⟨mid, a, b⟩ := split tail rest
    ⟨mid, ⟨next, output, w, a⟩, b⟩

theorem append_split (xs : List I) {ys : List I} {s t : S}
    (r : Trajectory W (xs ++ ys) s t) :
    let p := split xs r
    append p.2.1 p.2.2 = r := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨next, output, w, rest⟩ := r
    dsimp [split, append]
    rw [ih rest]

theorem split_append {xs ys : List I} {s m t : S}
    (a : Trajectory W xs s m) (b : Trajectory W ys m t) :
    split xs (append a b) = ⟨m, a, b⟩ := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨⟨h⟩⟩ := a
    cases h
    rfl
  | cons i xs ih =>
    obtain ⟨next, output, w, rest⟩ := a
    dsimp [append, split]
    rw [ih rest]

/-- Splitting at a prefix keeps the complete step data and the shared state. -/
def splitEquiv (xs ys : List I) (s t : S) :
    Trajectory W (xs ++ ys) s t ≃ Σ m, Trajectory W xs s m × Trajectory W ys m t where
  toFun := split xs
  invFun p := append p.2.1 p.2.2
  left_inv := append_split xs
  right_inv p := split_append p.2.1 p.2.2

theorem outputs_append {xs ys : List I} {s m t : S}
    (a : Trajectory W xs s m) (b : Trajectory W ys m t) :
    (append a b).outputs = a.outputs ++ b.outputs := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨⟨h⟩⟩ := a
    cases h
    rfl
  | cons i xs ih =>
    obtain ⟨next, output, w, rest⟩ := a
    dsimp [append, outputs]
    rw [ih rest]

def mapWitness {W' : I → S → S → O → Type*}
    (f : ∀ i s t o, W i s t o → W' i s t o) :
    {inputs : List I} → {s t : S} → Trajectory W inputs s t → Trajectory W' inputs s t
  | [], _, _, z => ⟨z.down⟩
  | i :: _, s, _, ⟨next, output, w, rest⟩ =>
    ⟨next, output, f i s next output w, mapWitness f rest⟩

/-- Tickwise maps retain the shared state and commute with gluing. -/
theorem mapWitness_append {W' : I → S → S → O → Type*}
    (f : ∀ i s t o, W i s t o → W' i s t o)
    {xs ys : List I} {s m t : S}
    (a : Trajectory W xs s m) (b : Trajectory W ys m t) :
    mapWitness f (a.append b) = (mapWitness f a).append (mapWitness f b) := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨⟨h⟩⟩ := a
    cases h
    rfl
  | cons i xs ih =>
    obtain ⟨next, output, w, rest⟩ := a
    simp only [append, mapWitness, ih]
    rfl

theorem mapWitness_split {W' : I → S → S → O → Type*}
    (f : ∀ i s t o, W i s t o → W' i s t o)
    (xs : List I) {ys : List I} {s t : S} (whole : Trajectory W (xs ++ ys) s t) :
    let halves := split xs whole
    split xs (mapWitness f whole) =
      ⟨halves.1, mapWitness f halves.2.1, mapWitness f halves.2.2⟩ := by
  dsimp only
  rw [← split_append (mapWitness f (split xs whole).2.1) (mapWitness f (split xs whole).2.2),
    ← mapWitness_append, append_split]

theorem outputs_mapWitness {W' : I → S → S → O → Type*}
    (f : ∀ i s t o, W i s t o → W' i s t o)
    {inputs : List I} {s t : S} (r : Trajectory W inputs s t) :
    (mapWitness f r).outputs = r.outputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i inputs ih =>
    obtain ⟨next, output, w, rest⟩ := r
    simp only [mapWitness, outputs, ih]

end Trajectory

/-- One tick reads an external input and the preceding state, then reports
a successor state and an output. The state is used one tick later. -/
abbrev Step (I S O : Type) := I → S → S × O

namespace Step

variable {I S O : Type} (step : Step I S O)

/-- Certify that the step produces precisely the proposed successor and output. -/
def Witness (i : I) (s t : S) (o : O) : Type := PLift (step i s = (t, o))

/-- Iterate the fixed step, returning the final state and all emitted outputs. -/
def run : List I → S → S × List O
  | [], s => (s, [])
  | i :: inputs, s =>
    let next := step i s
    let tail := run inputs next.1
    (tail.1, next.2 :: tail.2)

def trace (inputs : List I) (s : S) :
    Trajectory (Witness step) inputs s (run step inputs s).1 :=
  match inputs with
  | [] => ⟨⟨rfl⟩⟩
  | i :: tail => ⟨(step i s).1, (step i s).2, ⟨rfl⟩, trace tail (step i s).1⟩

theorem trace_outputs (inputs : List I) (s : S) :
    (trace step inputs s).outputs = (run step inputs s).2 := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i inputs ih =>
    simp only [trace, run, Trajectory.outputs, ih]

theorem trajectory_run {inputs : List I} {s t : S}
    (r : Trajectory (Witness step) inputs s t) : run step inputs s = (t, r.outputs) := by
  induction inputs generalizing s with
  | nil => exact congrArg (fun q => (q, [])) r.down.down
  | cons i inputs ih =>
    obtain ⟨next, output, ⟨h⟩, rest⟩ := r
    simp only [run, Trajectory.outputs, h, ih rest]

def Equilibrium (i : I) (s : S) : Prop := (step i s).1 = s

theorem equilibrium_iff_one_tick (i : I) (s : S) :
    Equilibrium step i s ↔ (run step [i] s).1 = s := Iff.rfl

theorem run_constant (i : I) (s : S) (h : Equilibrium step i s) (n : Nat) :
    run step (List.replicate n i) s = (s, List.replicate n (step i s).2) := by
  change (step i s).1 = s at h
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, run, h, ih]

open Instrumentation

/-- Step the actual input list and emit its output as the event. -/
def eventStep (p : List I × S) : AlgorithmStep (List I × S) O :=
  match p.1 with
  | [] => none
  | i :: xs => some ((xs, (step i p.2).1), (step i p.2).2)

theorem runObserved_eq (o : EventObserver O) (inputs : List I) (s : S) (initial : o.State) :
    runObserved (eventStep step) o inputs.length (inputs, s) initial =
      (([], (run step inputs s).1), (run step inputs s).2.foldl o.observe initial) := by
  induction inputs generalizing s initial with
  | nil => rfl
  | cons i xs ih =>
    exact ih (step i s).1 (o.observe initial (step i s).2)

theorem observed_trace (inputs : List I) (s : S) :
    (runObserved (eventStep step) (EventObserver.trace O) inputs.length (inputs, s) []).2.reverse =
      (trace step inputs s).outputs := by
  rw [runObserved_eq, EventObserver.fold_trace, List.append_nil, List.reverse_reverse,
    trace_outputs]

/-- The actual runner emits one event for each supplied input. -/
theorem observed_count (inputs : List I) (s : S) (initial : Nat) :
    let count : EventObserver O := ⟨Nat, 0, fun n _ => n + 1⟩
    (runObserved (eventStep step) count inputs.length (inputs, s) initial).2 =
      initial + inputs.length := by
  induction inputs generalizing s initial with
  | nil => rfl
  | cons i inputs ih =>
    change (runObserved (eventStep step) ⟨Nat, 0, fun n _ => n + 1⟩ inputs.length
      (inputs, (step i s).1) (initial + 1)).2 = initial + (inputs.length + 1)
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm 1]

end Step

end Incidence.Delayed
