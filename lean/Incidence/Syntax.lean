module

public import Mathlib.Basic.Finite.Prod

@[expose] public section

universe u v w x

namespace Incidence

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

structure Presentation (S : Signature.{u}) extends Diagram.{u, v} S where
  finiteVertex : ∀ s, Finite (Vertex s)
  finiteOccurrence : ∀ r, Finite (Occurrence r)

structure Hom {S : Signature} (A : Diagram.{u, v} S) (B : Diagram.{u, w} S) where
  vertex : (s : S.VSort) → A.Vertex s → B.Vertex s
  occurrence : (r : S.Label) → A.Occurrence r → B.Occurrence r
  port : ∀ r i e, vertex (S.sort r i) (A.port r i e) = B.port r i (occurrence r e)

namespace Hom

variable {S : Signature} {A : Diagram.{u,v} S} {B : Diagram.{u,w} S}
  {C : Diagram.{u,x} S}

@[ext] theorem ext_components {f g : Hom A B}
    (hv : f.vertex = g.vertex) (he : f.occurrence = g.occurrence) : f = g := by
  cases f
  cases g
  cases hv
  cases he
  rfl

def id (A : Diagram S) : Hom A A :=
  ⟨fun _ a => a, fun _ e => e, fun _ _ _ => rfl⟩

def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  vertex s a := g.vertex s (f.vertex s a)
  occurrence r e := g.occurrence r (f.occurrence r e)
  port r i e := by
    rw [f.port, g.port]

def Surjective (f : Hom A B) : Prop :=
  (∀ s, Function.Surjective (f.vertex s)) ∧
  (∀ r, Function.Surjective (f.occurrence r))

end Hom

/-- In sets a model has the diagram's types with no finiteness or monicity condition. -/
abbrev Model (S : Signature) := Diagram S

abbrev Assignment {S : Signature} (A : Presentation S) (M : Model S) := Hom A.toDiagram M

namespace Assignment

variable {S : Signature.{u}} {A : Presentation.{u,v} S} {B : Presentation.{u,w} S}
  {C : Presentation.{u,x} S} {M : Model S}

def restrict (f : Assignment B M) (q : Hom A.toDiagram B.toDiagram) : Assignment A M :=
  f.comp q

@[simp] theorem restrict_id (f : Assignment A M) :
    f.restrict (Hom.id A.toDiagram) = f := by
  apply Hom.ext_components <;> rfl

theorem restrict_comp (f : Assignment C M) (g : Hom B.toDiagram C.toDiagram)
    (q : Hom A.toDiagram B.toDiagram) :
    f.restrict (g.comp q) = (f.restrict g).restrict q := by
  apply Hom.ext_components <;> rfl

end Assignment

end Incidence
