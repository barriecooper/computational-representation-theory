module

/-!
# Observing an event stream

An observer reads events without choosing the next transition. Use
`EventObserver.project` to change the vocabulary before updating the state,
or `EventObserver.product` to feed one stream to two observers.
The trace stores the newest event first. Replay restores chronological order
even when updates do not commute.
-/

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

/-- A blank event still counts when a counter receives `some ()`. For example, forgetting
three payloads leaves three updates. Returning `none` for each occurrence skips all three.
This comparison concerns observer state, independently of the work to form the packets. -/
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

/-- Why a blank event still counts in Sharing. The fold first filters out omitted events
and keeps every projected unit value, even when all payloads are indistinguishable.
The incoming state need not be the initial state. -/
theorem fold_project {Rich Coarse : Type} (observer : EventObserver Coarse)
    (projection : Rich → Option Coarse) (events : List Rich) (state : observer.State) :
    events.foldl (observer.project projection).observe state =
      (events.filterMap projection).foldl observer.observe state := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
    rw [List.foldl_cons, ih]
    cases h : projection event <;> simp [project, h]

/-- Recording a suffix prepends its reversal to the stored history. The order is visible to an
observer that remembers the first packet even though a counter cannot detect it. -/
theorem fold_trace {EventType : Type} (events state : List EventType) :
    events.foldl (trace EventType).observe state = events.reverse ++ state := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
    rw [List.foldl_cons, ih]
    simp [trace, List.reverse_cons, List.append_assoc]

end EventObserver

end Incidence.Instrumentation

namespace Incidence.Instrumentation.EventObserver

/-- A map of interpretations that preserves both initialization and each update. -/
structure Hom {E : Type} (source target : EventObserver E) where
  map : source.State → target.State
  initial : map source.initial = target.initial
  update : ∀ s e, map (source.observe s e) = target.observe (map s) e

def Hom.id {E : Type} (o : EventObserver E) : Hom o o :=
  ⟨fun s => s, rfl, fun _ _ => rfl⟩

def Hom.comp {E : Type} {a b c : EventObserver E} (g : Hom b c) (f : Hom a b) :
    Hom a c where
  map := g.map ∘ f.map
  initial := by simp [f.initial, g.initial]
  update s e := by simp [f.update, g.update]

@[simp] theorem Hom.comp_id {E : Type} {a b : EventObserver E} (f : Hom a b) :
    f.comp (Hom.id a) = f := by cases f; rfl

@[simp] theorem Hom.id_comp {E : Type} {a b : EventObserver E} (f : Hom a b) :
    (Hom.id b).comp f = f := by cases f; rfl

theorem Hom.comp_assoc {E : Type} {a b c d : EventObserver E}
    (h : Hom c d) (g : Hom b c) (f : Hom a b) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

theorem Hom.fold {E : Type} {a b : EventObserver E} (f : Hom a b)
    (events : List E) (s : a.State) :
    f.map (events.foldl a.observe s) = events.foldl b.observe (f.map s) := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons, ih, f.update]

def productLeft {E : Type} (a b : EventObserver E) : Hom (a.product b) a :=
  ⟨Prod.fst, rfl, fun _ _ => rfl⟩

def productRight {E : Type} (a b : EventObserver E) : Hom (a.product b) b :=
  ⟨Prod.snd, rfl, fun _ _ => rfl⟩

def toNoOp {E : Type} (o : EventObserver E) : Hom o (noOp E) :=
  ⟨fun _ => (), rfl, fun _ _ => rfl⟩

theorem toNoOp_unique {E : Type} (o : EventObserver E) (f : Hom o (noOp E)) :
    f = toNoOp o := by
  cases f
  congr

/-- Interpret a reverse trace from any incoming state. -/
theorem replay_update {E : Type} (o : EventObserver E) (s : o.State)
    (events : List E) (event : E) :
    (event :: events).reverse.foldl o.observe s =
      o.observe (events.reverse.foldl o.observe s) event := by
  simp [List.reverse_cons, List.foldl_append]

/-- Replay a reverse trace starting at the target's initial state. For a
partially processed stream use a fold from its incoming state instead. -/
def fromTrace {E : Type} (o : EventObserver E) : Hom (trace E) o :=
  ⟨fun events => events.reverse.foldl o.observe o.initial, rfl,
    fun events event => replay_update o o.initial events event⟩

/-- A map preserving the empty trace and every update has no choice about replay. This recovers
an observation of a supplied trace without reconstructing the computation that emitted it. -/
theorem fromTrace_unique {E : Type} (o : EventObserver E) (f : Hom (trace E) o) :
    f = fromTrace o := by
  have h (events : List E) : f.map events = (fromTrace o).map events := by
    induction events with
    | nil => exact f.initial
    | cons e es ih => exact (f.update es e).trans ((congrArg (fun s => o.observe s e) ih).trans ((fromTrace o).update es e).symm)
  cases f
  congr
  exact funext h

theorem fold_append {E : Type} (o : EventObserver E) (xs ys : List E) (s : o.State) :
    (xs ++ ys).foldl o.observe s = ys.foldl o.observe (xs.foldl o.observe s) :=
  List.foldl_append

theorem project_comp_update {E F G : Type} (o : EventObserver G)
    (p : E → Option F) (q : F → Option G) (s : o.State) (e : E) :
    ((o.project q).project p).observe s e =
      (o.project (fun x => (p x).bind q)).observe s e := by
  cases h : p e <;> simp [project, h]

end Incidence.Instrumentation.EventObserver
