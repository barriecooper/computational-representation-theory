module

public import Mathlib.Basic.Finite.Prod

/-!
# Typed incidence data

A signature specifies ordered ports. A presentation supplies finite sites
and a model supplies possible values and relation witnesses. Start with
`Assignment`: even coincident port values need not determine the chosen
occurrence. Restrict along a syntax map to retain that choice.
-/

@[expose] public section

universe u v w x

namespace Incidence

/-- Finite sort and label alphabets with one typed slot per port position. -/
structure Signature where
  VSort : Type u
  Label : Type u
  finiteSort : Finite VSort
  finiteLabel : Finite Label
  arity : Label → Nat
  sort : (r : Label) → Fin (arity r) → VSort

/-- Common underlying diagram for finite syntax and arbitrary semantic types. -/
structure Diagram (S : Signature.{u}) where
  Vertex : S.VSort → Type v
  Occurrence : S.Label → Type v
  port : (r : S.Label) → (i : Fin (S.arity r)) → Occurrence r → Vertex (S.sort r i)

/-- Finite diagram. Different positions may address the same vertex. -/
structure Presentation (S : Signature.{u}) extends Diagram.{u, v} S where
  finiteVertex : ∀ s, Finite (Vertex s)
  finiteOccurrence : ∀ r, Finite (Occurrence r)

/-- Map both kinds of site, respecting each port without permuting positions. -/
structure Hom {S : Signature} (A : Diagram.{u, v} S) (B : Diagram.{u, w} S) where
  vertex : (s : S.VSort) → A.Vertex s → B.Vertex s
  occurrence : (r : S.Label) → A.Occurrence r → B.Occurrence r
  port : ∀ r i e, vertex (S.sort r i) (A.port r i e) = B.port r i (occurrence r e)

namespace Hom

variable {S : Signature} {A : Diagram.{u,v} S} {B : Diagram.{u,w} S}
  {C : Diagram.{u,x} S}

/-- Equality needs both component maps. The commutation proofs are irrelevant. -/
@[ext] theorem ext_components {f g : Hom A B}
    (hv : f.vertex = g.vertex) (he : f.occurrence = g.occurrence) : f = g := by
  cases f
  cases g
  cases hv
  cases he
  rfl

/-- Keep every vertex and occurrence in place. -/
def id (A : Diagram S) : Hom A A :=
  ⟨fun _ a => a, fun _ e => e, fun _ _ _ => rfl⟩

/-- Compose component maps, chaining the two port equations. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  vertex s a := g.vertex s (f.vertex s a)
  occurrence r e := g.occurrence r (f.occurrence r e)
  port r i e := by
    rw [f.port, g.port]

/-- Require preimages of occurrences too, including those with no ports. -/
def Surjective (f : Hom A B) : Prop :=
  (∀ s, Function.Surjective (f.vertex s)) ∧
  (∀ r, Function.Surjective (f.occurrence r))

end Hom

/-- In sets a model has the diagram's types with no finiteness or monicity condition. -/
abbrev Model (S : Signature) := Diagram S

/-- A full witness chooses vertex values and a compatible witness for every occurrence. -/
abbrev Assignment {S : Signature} (A : Presentation S) (M : Model S) := Hom A.toDiagram M

namespace Assignment

variable {S : Signature.{u}} {A : Presentation.{u,v} S} {B : Presentation.{u,w} S}
  {C : Presentation.{u,x} S} {M : Model S}

/-- Pull a full assignment back along a syntax map, retaining occurrence data. -/
def restrict (f : Assignment B M) (q : Hom A.toDiagram B.toDiagram) : Assignment A M :=
  f.comp q

/-- Restriction to the unchanged diagram preserves all choices. -/
@[simp] theorem restrict_id (f : Assignment A M) :
    f.restrict (Hom.id A.toDiagram) = f := by
  apply Hom.ext_components <;> rfl

/-- Successive restrictions agree with restriction along the composite. -/
theorem restrict_comp (f : Assignment C M) (g : Hom B.toDiagram C.toDiagram)
    (q : Hom A.toDiagram B.toDiagram) :
    f.restrict (g.comp q) = (f.restrict g).restrict q := by
  apply Hom.ext_components <;> rfl

end Assignment

end Incidence
