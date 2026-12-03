module

@[expose] public section

namespace Incidence.Instrumentation

/- The observer interface comes from GraphAlgorithmsComplexity/Instrumentation/Basic.lean
at graph-algorithms-complexity commit 5a758b721293a5e06d6b242b8392d7f8c77e187c.
Projection and reverse-list recording adapt Instrumentation/SearchTrace.lean at that commit. -/

/-- A small interpreter for events of an arbitrary vocabulary. -/
structure EventObserver (EventType : Type) where
  State : Type
  initial : State
  observe : State → EventType → State

namespace EventObserver

abbrev noOp (EventType : Type) : EventObserver EventType where
  State := Unit
  initial := ()
  observe state _ := state

/-- Interpret rich events through an optional coarse projection. -/
abbrev project {Rich Coarse : Type} (observer : EventObserver Coarse)
    (projection : Rich → Option Coarse) : EventObserver Rich where
  State := observer.State
  initial := observer.initial
  observe state event :=
    match projection event with
    | some coarse => observer.observe state coarse
    | none => state

/-- Accumulate events in reverse order. Reverse once to read the chronological trace. -/
abbrev trace (EventType : Type) : EventObserver EventType where
  State := List EventType
  initial := []
  observe events event := event :: events

abbrev product {EventType : Type} (left right : EventObserver EventType) :
    EventObserver EventType where
  State := left.State × right.State
  initial := (left.initial, right.initial)
  observe state event := (left.observe state.1 event, right.observe state.2 event)

theorem fold_product {EventType : Type} (left right : EventObserver EventType)
    (events : List EventType) (state : left.State × right.State) :
    events.foldl (left.product right).observe state =
      (events.foldl left.observe state.1, events.foldl right.observe state.2) := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih => exact ih _

theorem fold_project {Rich Coarse : Type} (observer : EventObserver Coarse)
    (projection : Rich → Option Coarse) (events : List Rich) (state : observer.State) :
    events.foldl (observer.project projection).observe state =
      (events.filterMap projection).foldl observer.observe state := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
    rw [List.foldl_cons, ih]
    cases h : projection event <;> simp [project, h]

theorem fold_trace {EventType : Type} (events state : List EventType) :
    events.foldl (trace EventType).observe state = events.reverse ++ state := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
    rw [List.foldl_cons, ih]
    simp [trace, List.reverse_cons, List.append_assoc]

end EventObserver

end Incidence.Instrumentation
