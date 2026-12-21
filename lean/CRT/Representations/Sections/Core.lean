module

public import CRT.Representations.Unfolding.Unfolding

/-!
# Actual sections and their observations

A point in the state space records a choice above the input. Start with
`BoundarySpan.Section` to keep those choices or `Represents` when only
existence of a prescribed readout matters.
-/

@[expose] public section

namespace Incidence

/-- States carry both an input address and an observable output. -/
structure BoundarySpan (A B : Type*) where
  State : Type*
  input : State → A
  output : State → B

namespace BoundarySpan

variable {A B : Type*} {Y Z W : BoundarySpan A B}
variable {U V T : Type*}

/-- A section over a specified input map. -/
def Section (Y : BoundarySpan A B) (j : U → A) := {s : U → Y.State // Y.input ∘ s = j}

/-- Read the output at each selected state, possibly losing hidden choices. -/
def Section.observe {j : U → A} (s : Y.Section j) : U → B := Y.output ∘ s.val

/-- Some section over the specified input map has exactly this readout. -/
def Represents (Y : BoundarySpan A B) (j : U → A) (f : U → B) : Prop :=
  ∃ s : Y.Section j, s.observe = f

/-- Reindex the selected states along a map of parameter domains. -/
def Section.restrict {j : V → A} (s : Y.Section j) (i : U → V) :
    Y.Section (j ∘ i) :=
  ⟨s.val ∘ i, congrArg (fun g => g ∘ i) s.property⟩

theorem Section.restrict_id {j : U → A} (s : Y.Section j) :
    (s.restrict id).val = s.val := rfl

theorem Section.restrict_comp {j : T → A} (s : Y.Section j) (i : U → V) (k : V → T) :
    (s.restrict (k ∘ i)).val = ((s.restrict k).restrict i).val := rfl

theorem Section.observe_restrict {j : V → A} (s : Y.Section j) (i : U → V) :
    (s.restrict i).observe = s.observe ∘ i := rfl

structure Map (Y Z : BoundarySpan A B) where
  act : Y.State → Z.State
  input_eq : Z.input ∘ act = Y.input
  output_eq : Z.output ∘ act = Y.output

def Map.id (Y : BoundarySpan A B) : Map Y Y := ⟨_root_.id, rfl, rfl⟩

def Map.comp (k : Map Z W) (h : Map Y Z) : Map Y W :=
  ⟨k.act ∘ h.act, (congrArg (fun g => g ∘ h.act) k.input_eq).trans h.input_eq,
    (congrArg (fun g => g ∘ h.act) k.output_eq).trans h.output_eq⟩

def Map.transport (h : Map Y Z) {j : U → A} (s : Y.Section j) : Z.Section j :=
  ⟨h.act ∘ s.val, (congrArg (fun g => g ∘ s.val) h.input_eq).trans s.property⟩

theorem Map.observe_transport (h : Map Y Z) {j : U → A} (s : Y.Section j) :
    (h.transport s).observe = s.observe :=
  congrArg (fun g => g ∘ s.val) h.output_eq

theorem Map.transport_restrict (h : Map Y Z) {j : V → A} (s : Y.Section j) (i : U → V) :
    h.transport (s.restrict i) = (h.transport s).restrict i := rfl

theorem Map.transport_id {j : U → A} (s : Y.Section j) : (Map.id Y).transport s = s := rfl

theorem Map.transport_comp (k : Map Z W) (h : Map Y Z) {j : U → A} (s : Y.Section j) :
    (k.comp h).transport s = k.transport (h.transport s) := rfl

def Section.Extends {j : V → A} (s : Y.Section (j ∘ i)) (t : Y.Section j) : Prop :=
  t.restrict i = s

def Section.ExtendsObservation {j : V → A} (s : Y.Section (j ∘ i)) (t : Z.Section j) : Prop :=
  (t.restrict i).observe = s.observe

theorem Section.Extends.observation {j : V → A} {i : U → V}
    {s : Y.Section (j ∘ i)} {t : Y.Section j} (h : s.Extends t) :
    s.ExtendsObservation t :=
  congrArg Section.observe h

def twoStates : BoundarySpan Unit Unit := ⟨Bool, fun _ => (), fun _ => ()⟩

theorem observation_agreement_without_section_agreement :
    let j : Unit → Unit := id
    let s : twoStates.Section j := ⟨fun _ => false, rfl⟩
    let t : twoStates.Section j := ⟨fun _ => true, rfl⟩
    s.ExtendsObservation (i := id) t ∧ ¬ s.Extends (i := id) t := by
  dsimp [Section.ExtendsObservation, Section.Extends]
  exact ⟨rfl, fun h => Bool.noConfusion (congrArg (fun s => s.val ()) h)⟩

/-- Pull back the input boundary to a specified domain map. -/
def pullback (Y : BoundarySpan A B) (j : U → A) : BoundarySpan U B :=
  ⟨{q : U × Y.State // Y.input q.2 = j q.1}, fun q => q.val.1,
    fun q => Y.output q.val.2⟩

def sectionPullbackEquiv (Y : BoundarySpan A B) (j : U → A) :
    Y.Section j ≃ (Y.pullback j).Section (id : U → U) where
  toFun s := ⟨fun x => ⟨(x, s.val x), congrFun s.property x⟩, rfl⟩
  invFun t := ⟨fun x => (t.val x).val.2, by
    funext x
    exact (t.val x).property.trans (congrArg j (congrFun t.property x))⟩
  left_inv _ := rfl
  right_inv t := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact Prod.ext (congrFun t.property x).symm rfl

theorem sectionPullback_observe (Y : BoundarySpan A B) (j : U → A) (s : Y.Section j) :
    (Y.sectionPullbackEquiv j s).observe = s.observe := rfl

theorem observable_extension_without_internal_extension :
    let Y : BoundarySpan Bool Unit := ⟨Unit, fun _ => false, id⟩
    let Z : BoundarySpan Bool Unit := ⟨Bool, id, fun _ => ()⟩
    let i : Unit → Bool := fun _ => false
    let s : Y.Section (id ∘ i) := ⟨id, rfl⟩
    (∃ t : Z.Section id, s.ExtendsObservation t) ∧
      ¬ (∃ t : Y.Section id, s.Extends t) := by
  dsimp
  refine ⟨⟨⟨id, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨t, _⟩
  exact Bool.noConfusion (congrFun t.property true)

end BoundarySpan

namespace OperandDAG

variable {V Input Scalar Label : Type*} [Fintype V] (D : OperandDAG V Input Scalar Label)
variable (M : Model D.incidenceSignature)

/-- A boundary is evaluated on assignments. Folded boundaries are chosen on
the unfolding and pulled back along the existing coherent-assignment equivalence. -/
def unfoldedSpan {A B : Type*} (p : Assignment D.unfolded M → A)
    (b : Assignment D.unfolded M → B) : BoundarySpan A B :=
  ⟨Assignment D.unfolded M, p, b⟩

noncomputable def foldedSpan {A B : Type*} (p : Assignment D.unfolded M → A)
    (b : Assignment D.unfolded M → B) : BoundarySpan A B :=
  ⟨Assignment D.reachable M, fun a => p (D.unfoldedAssignments M a).val,
    fun a => b (D.unfoldedAssignments M a).val⟩

noncomputable def foldTransport {A B : Type*} (p : Assignment D.unfolded M → A)
    (b : Assignment D.unfolded M → B) :
    BoundarySpan.Map (D.foldedSpan M p b) (D.unfoldedSpan M p b) :=
  ⟨fun a => (D.unfoldedAssignments M a).val, rfl, rfl⟩

theorem unfoldedSection_descends {A B U : Type*} (p : Assignment D.unfolded M → A)
    (b : Assignment D.unfolded M → B) (j : U → A)
    (s : (D.unfoldedSpan M p b).Section j) :
    (∃ t : (D.foldedSpan M p b).Section j, (D.foldTransport M p b).transport t = s) ↔
      ∀ x, VertexCoherent D.fold (s.val x) ∧ WitnessCoherent D.fold (s.val x) := by
  constructor
  · rintro ⟨t, rfl⟩ x
    exact (D.unfoldedAssignments M (t.val x)).property
  · intro h
    let a (x : U) := (D.unfoldedAssignments M).symm ⟨s.val x, h x⟩
    have ha (x : U) : (D.unfoldedAssignments M (a x)).val = s.val x :=
      congrArg Subtype.val ((D.unfoldedAssignments M).apply_symm_apply ⟨s.val x, h x⟩)
    refine ⟨⟨a, ?_⟩, Subtype.ext (funext ha)⟩
    funext x
    change p (D.unfoldedAssignments M (a x)).val = j x
    rw [ha]
    exact congrFun s.property x

theorem folded_pullback_observe {A B U : Type*} (p : Assignment D.unfolded M → A)
    (b : Assignment D.unfolded M → B) (j : U → A)
    (s : (D.foldedSpan M p b).Section j) :
    ((D.unfoldedSpan M p b).sectionPullbackEquiv j ((D.foldTransport M p b).transport s)).observe =
      s.observe :=
  (D.foldTransport M p b).observe_transport s

end OperandDAG

end Incidence
