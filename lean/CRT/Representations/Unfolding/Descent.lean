module

public import CRT.Foundations.Presentations.Syntax

@[expose] public section

universe u v w x

namespace Incidence

variable {S : Signature.{u}} {T : Presentation.{u,v} S} {G : Presentation.{u,w} S}

def kernelPair (q : Hom T.toDiagram G.toDiagram) : Presentation.{u,v} S where
  Vertex s := {p : T.Vertex s × T.Vertex s // q.vertex s p.1 = q.vertex s p.2}
  Occurrence r :=
    {p : T.Occurrence r × T.Occurrence r // q.occurrence r p.1 = q.occurrence r p.2}
  port r i e := ⟨(T.port r i e.val.1, T.port r i e.val.2), by
    rw [q.port, q.port, e.property]⟩
  finiteVertex s := by
    let := T.finiteVertex s
    infer_instance
  finiteOccurrence r := by
    let := T.finiteOccurrence r
    infer_instance

def first (q : Hom T.toDiagram G.toDiagram) : Hom (kernelPair q).toDiagram T.toDiagram :=
  ⟨fun _ p => p.val.1, fun _ p => p.val.1, fun _ _ _ => rfl⟩

def second (q : Hom T.toDiagram G.toDiagram) : Hom (kernelPair q).toDiagram T.toDiagram :=
  ⟨fun _ p => p.val.2, fun _ p => p.val.2, fun _ _ _ => rfl⟩

theorem kernelPair_commutes (q : Hom T.toDiagram G.toDiagram) :
    q.comp (first q) = q.comp (second q) :=
  Hom.ext_components (funext fun _ => funext fun p => p.property)
    (funext fun _ => funext fun p => p.property)

variable {X : Diagram.{u,x} S}

def VertexCoherent (q : Hom T.toDiagram G.toDiagram) (f : Hom T.toDiagram X) : Prop :=
  ∀ s a b, q.vertex s a = q.vertex s b → f.vertex s a = f.vertex s b

def WitnessCoherent (q : Hom T.toDiagram G.toDiagram) (f : Hom T.toDiagram X) : Prop :=
  ∀ r a b, q.occurrence r a = q.occurrence r b → f.occurrence r a = f.occurrence r b

theorem equalizes_iff (q : Hom T.toDiagram G.toDiagram) (f : Hom T.toDiagram X) :
    f.comp (first q) = f.comp (second q) ↔ VertexCoherent q f ∧ WitnessCoherent q f := by
  constructor
  · intro h
    exact ⟨fun s a b e => congrArg (fun k => k.vertex s ⟨(a,b), e⟩) h,
      fun r a b e => congrArg (fun k => k.occurrence r ⟨(a,b), e⟩) h⟩
  · rintro ⟨hv, he⟩
    exact Hom.ext_components (funext fun s => funext fun p => hv s _ _ p.property)
      (funext fun r => funext fun p => he r _ _ p.property)

theorem comp_injective {q : Hom T.toDiagram G.toDiagram} (hq : q.Surjective) :
    Function.Injective (fun f : Hom G.toDiagram X => f.comp q) := by
  intro f g h
  apply Hom.ext_components
  · funext s v
    obtain ⟨a, rfl⟩ := hq.1 s v
    exact congrArg (fun k => k.vertex s a) h
  · funext r e
    obtain ⟨a, rfl⟩ := hq.2 r e
    exact congrArg (fun k => k.occurrence r a) h

/-- A surjective incidence map is the coequaliser of its componentwise kernel pair. -/
theorem existsUnique_factor {q : Hom T.toDiagram G.toDiagram} (hq : q.Surjective)
    {f : Hom T.toDiagram X} (hf : f.comp (first q) = f.comp (second q)) :
    ∃! g : Hom G.toDiagram X, g.comp q = f := by
  obtain ⟨hv, he⟩ := (equalizes_iff q f).mp hf
  choose v hvq using hq.1
  choose e heq using hq.2
  have vertex_eq (s) (a : T.Vertex s) :
      f.vertex s (v s (q.vertex s a)) = f.vertex s a :=
    hv s _ _ (hvq s _)
  have occurrence_eq (r) (a : T.Occurrence r) :
      f.occurrence r (e r (q.occurrence r a)) = f.occurrence r a :=
    he r _ _ (heq r _)
  let g : Hom G.toDiagram X :=
    { vertex := fun s b => f.vertex s (v s b)
      occurrence := fun r b => f.occurrence r (e r b)
      port := by
        intro r i b
        obtain ⟨a, rfl⟩ := hq.2 r b
        rw [← q.port, vertex_eq, occurrence_eq, f.port] }
  have hg : g.comp q = f :=
    Hom.ext_components (funext fun s => funext (vertex_eq s))
      (funext fun r => funext (occurrence_eq r))
  exact ⟨g, hg, fun k hk => comp_injective hq (hk.trans hg.symm)⟩

/-- Restriction onto assignments coherent on both sorts of components. -/
noncomputable def restrictionEquiv {q : Hom T.toDiagram G.toDiagram} (hq : q.Surjective)
    (M : Model.{u,x} S) :
    Assignment G M ≃ {f : Assignment T M // VertexCoherent q f ∧ WitnessCoherent q f} :=
  Equiv.ofBijective
    (fun g => ⟨g.restrict q,
      fun s _ _ h => congrArg (g.vertex s) h,
      fun r _ _ h => congrArg (g.occurrence r) h⟩)
    ⟨fun _ _ h => comp_injective hq (congrArg Subtype.val h),
      fun f => by
        obtain ⟨g, hg, _⟩ := existsUnique_factor hq ((equalizes_iff q f.val).mpr f.property)
        exact ⟨g, Subtype.ext hg⟩⟩

end Incidence
