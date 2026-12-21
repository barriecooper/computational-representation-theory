module

public import CRT.Foundations.Presentations.Feedback
public import CRT.Foundations.DAG.InterfacePaths
public import CRT.Execution.Feedback.Delayed
public import CRT.Representations.Feedback.TimeExpansion

/-!
# Small feedback presentations

Use a binary relation with one wire sort to test feedback conventions.
The toggle slice has no local wires and connects the two state positions
by one occurrence, so its time expansion isolates bank sharing.
-/

@[expose] public section

namespace Incidence.FeedbackControls

/-- One vertex sort and one binary label for testing state transitions. -/
abbrev sig : Signature := ⟨Unit, Unit, inferInstance, inferInstance, fun _ => 2, fun _ _ => ()⟩

abbrev gate : Presentation sig where
  Vertex _ := Fin 2
  Occurrence _ := Unit
  port _ i _ := i
  finiteVertex _ := inferInstance
  finiteOccurrence _ := inferInstance

abbrev wire : Presentation sig where
  Vertex _ := Unit
  Occurrence _ := Empty
  port _ _ e := e.elim
  finiteVertex _ := inferInstance
  finiteOccurrence _ := inferInstance

abbrev endAt (i : Fin 2) : Hom wire.toDiagram gate.toDiagram :=
  ⟨fun _ _ => i, fun _ e => e.elim, fun _ _ e => e.elim⟩

abbrev gates (op : Bool → Bool) : Model sig where
  Vertex _ := Bool
  Occurrence _ := Bool
  port _ i x := if i = 0 then x else op x

abbrev openGate (op : Bool → Bool) (x : Bool) : Assignment gate (gates op) :=
  ⟨fun _ i => if i = 0 then x else op x, fun _ _ => x, fun _ _ _ => rfl⟩

private theorem closed_ports {op : Bool → Bool}
    (q : Assignment (Feedback.close (endAt 0) (endAt 1)) (gates op)) :
    ∃ x : Bool, x = op x := by
  let p := Feedback.assignmentEquiv (endAt 0) (endAt 1) (gates op) q
  have h0 : p.val.vertex () 0 = p.val.occurrence () () := p.val.port () 0 ()
  have h1 : p.val.vertex () 1 = op (p.val.occurrence () ()) := p.val.port () 1 ()
  have same : p.val.vertex () 0 = p.val.vertex () 1 :=
    congrArg (fun h : Assignment wire (gates op) => h.vertex () ()) p.property
  exact ⟨_, h0.symm.trans (same.trans h1)⟩

theorem negation_has_no_closed_assignment :
    IsEmpty (Assignment (Feedback.close (endAt 0) (endAt 1)) (gates Bool.not)) :=
  ⟨fun q => by
    obtain ⟨x, hx⟩ := closed_ports q
    cases x <;> contradiction⟩

abbrev closedIdentity (x : Bool) :
    Assignment (Feedback.close (endAt 0) (endAt 1)) (gates id) :=
  (Feedback.assignmentEquiv (endAt 0) (endAt 1) (gates id)).symm
    ⟨openGate id x, Hom.ext_components rfl (funext fun _ => funext fun (e : Empty) => e.elim)⟩

theorem identity_has_distinct_closed_assignments :
    closedIdentity false ≠ closedIdentity true := by
  intro h
  have h' := congrArg (fun p => p.occurrence () ((Feedback.quotient (endAt 0) (endAt 1)).occurrence () ())) h
  exact Bool.noConfusion h'

open InterfacePaths

abbrev upward (a b : Bool) := a = false ∧ b = true
abbrev downward (a b : Bool) := a = true ∧ b = false

private theorem singleArrow_acyclic {V : Type} {x y : V} (hxy : x ≠ y) :
    Acyclic (fun a b => a = x ∧ b = y) := by
  have single {a b : V} (path : Relation.TransGen (fun a b => a = x ∧ b = y) a b) :
      a = x ∧ b = y := by
    induction path with
    | single e => exact e
    | tail _ e prior => exact False.elim (hxy (e.1.symm.trans prior.2))
  intro a path
  obtain ⟨hx, hy⟩ := single path
  exact hxy (hx.symm.trans hy)

theorem upward_acyclic : Acyclic upward := singleArrow_acyclic (by decide)

theorem downward_acyclic : Acyclic downward := singleArrow_acyclic (by decide)

theorem opposite_arrows_cycle : ¬ Acyclic (joined upward downward) :=
  fun h => h false (.tail (.single (Or.inl ⟨rfl, rfl⟩))
    (Or.inr ⟨rfl, rfl⟩))

/-- Sharing two boundary vertices can preserve acyclicity when both
pieces agree on their direction. -/
theorem parallel_arrows_acyclic : Acyclic (joined upward upward) := by
  apply acyclic_of_time_rank _ (fun _ => 0) Bool.toNat
  intro a b e
  have h : upward a b := e.elim id id
  obtain ⟨rfl, rfl⟩ := h
  exact Or.inr ⟨rfl, by decide⟩

/-- One binary occurrence reads the old bit and supplies its successor. -/
abbrev toggleSlice : TimeExpansion.Slice sig where
  Local _ := Empty
  StateWire _ := Unit
  Occurrence _ := Unit
  port _ i _ := .inr (i != 0, ())
  finiteLocal _ := inferInstance
  finiteState _ := inferInstance
  finiteOccurrence _ := inferInstance

abbrev toggleSchedule : toggleSlice.Schedule 2 (gates Bool.not) where
  state _ k _ := k == 1
  frame k :=
    { vertex := fun _ v => match v with
        | .inl e => e.elim
        | .inr (next, _) => if next then !(k == 1) else k == 1
      occurrence := fun _ _ => k == 1
      port := by
        intro _ i _
        change (if i != 0 then !(k == 1) else k == 1) =
          (if i = 0 then k == 1 else !(k == 1))
        by_cases h : i = 0 <;> simp [h] }
  previous := by intro k _ _; cases k using Fin.cases <;> rfl
  next := by
    intro k _ _
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k

theorem expanded_toggle_two :
    let a := toggleSlice.fromSchedule toggleSchedule
    a.vertex () (.inr (0, ())) = false ∧ a.vertex () (.inr (1, ())) = true ∧
      a.vertex () (.inr (2, ())) = false := ⟨rfl, rfl, rfl⟩

open Delayed

abbrev toggle : Step Unit Bool Bool := fun _ s => (!s, !s)
abbrev hold : Step Unit Bool Bool := fun _ s => (s, s)
abbrev accumulate : Step Nat Nat Nat := fun i s => (s + i, s + i)

theorem toggle_zero : Step.run toggle [] false = (false, []) := rfl
theorem toggle_two : Step.run toggle [(), ()] false = (false, [true, false]) := rfl
theorem hold_two : Step.run hold [(), ()] true = (true, [true, true]) := rfl
theorem accumulate_three : Step.run accumulate [1, 2, 3] 0 = (6, [1, 3, 6]) := rfl

end Incidence.FeedbackControls
