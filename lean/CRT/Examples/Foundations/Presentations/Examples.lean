module

public import CRT.Representations.Unfolding.Descent

@[expose] public section

namespace Incidence.Examples

def binarySignature : Signature where
  VSort := Unit
  Label := Unit
  finiteSort := inferInstance
  finiteLabel := inferInstance
  arity _ := 2
  sort _ _ := ()

def empty : Presentation binarySignature where
  Vertex _ := Fin 0
  Occurrence _ := Fin 0
  port _ _ e := e
  finiteVertex _ := inferInstance
  finiteOccurrence _ := inferInstance

theorem empty_unique (M : Model binarySignature) : ∃! _a : Assignment empty M, True := by
  let a : Assignment empty M := ⟨fun _ v => v.elim0, fun _ e => e.elim0,
    fun _ _ e => e.elim0⟩
  refine ⟨a, trivial, fun b _ => Hom.ext_components ?_ ?_⟩
  · funext s v
    exact v.elim0
  · funext r e
    exact e.elim0

def repeated (E : Type) [Finite E] : Presentation binarySignature where
  Vertex _ := Unit
  Occurrence _ := E
  port _ _ _ := ()
  finiteVertex _ := inferInstance
  finiteOccurrence _ := inferInstance

def fold : Hom (repeated Bool).toDiagram (repeated Unit).toDiagram :=
  ⟨fun _ _ => (), fun _ _ => (), fun _ _ _ => rfl⟩

theorem fold_surjective : fold.Surjective := by
  constructor
  · intro s v
    exact ⟨(), @Subsingleton.elim Unit _ _ _⟩
  · intro r e
    exact ⟨false, @Subsingleton.elim Unit _ _ _⟩

theorem fold_not_injective : ¬ Function.Injective (fold.occurrence ()) := by
  intro h
  exact Bool.false_ne_true (h (show fold.occurrence () false = fold.occurrence () true from rfl))

theorem repeated_ports (e : Bool) :
    (repeated Bool).port () (0 : Fin 2) e = (repeated Bool).port () (1 : Fin 2) e := rfl

/-- Independent expected image: the two Bool occurrences must carry the same witness. -/
theorem descends_iff_same_witness (a : Assignment (repeated Bool) (repeated Bool).toDiagram) :
    (∃ b : Assignment (repeated Unit) (repeated Bool).toDiagram, b.restrict fold = a) ↔
      a.occurrence () false = a.occurrence () true := by
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro h
    let b : Assignment (repeated Unit) (repeated Bool).toDiagram :=
      ⟨fun _ _ => (), fun _ _ => a.occurrence () false, fun _ _ _ => rfl⟩
    refine ⟨b, Hom.ext_components ?_ ?_⟩
    · funext s v
      exact @Subsingleton.elim Unit _ _ _
    · funext r e
      cases r
      cases e
      · rfl
      · exact h

/-- Both witnesses have the same port tuple, and all vertex values agree. -/
theorem vertex_coherence_alone_insufficient :
    let a := Hom.id (repeated Bool).toDiagram
    VertexCoherent fold a ∧
      ¬ ∃ b : Assignment (repeated Unit) (repeated Bool).toDiagram, b.restrict fold = a := by
  exact ⟨fun _ _ _ _ => @Subsingleton.elim Unit _ _ _,
    fun h => Bool.false_ne_true ((descends_iff_same_witness _).mp h)⟩

end Incidence.Examples
