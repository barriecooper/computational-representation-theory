module

public import CRT.Foundations.Presentations.Pushout
public import CRT.Representations.Sections.Core

/-!
# Transport across a common incidence interface

A map of spans induces a map of glued diagrams. Restriction reverses
that direction. Use `Compatible` to check all shared choices before
passing to sections with paired outputs.
-/

@[expose] public section

namespace Incidence

namespace Hom

theorem comp_assoc {S : Signature} {A B C D : Diagram S}
    (k : Hom C D) (g : Hom B C) (f : Hom A B) :
    (k.comp g).comp f = k.comp (g.comp f) :=
  ext_components rfl rfl

end Hom

namespace Assignment

variable {S : Signature} {A B C : Presentation S} {M : Model S}

/-- Read a model assignment through a syntax map. -/
def pullback (f : Hom A.toDiagram B.toDiagram) : Assignment B M → Assignment A M :=
  fun k => k.restrict f

@[simp] theorem pullback_id : pullback (M := M) (Hom.id A.toDiagram) = id :=
  funext restrict_id

theorem pullback_comp (g : Hom B.toDiagram C.toDiagram) (f : Hom A.toDiagram B.toDiagram) :
    pullback (M := M) (g.comp f) = pullback f ∘ pullback g :=
  funext fun k => restrict_comp k g f

end Assignment

namespace Pushout

variable {S : Signature} {H A B H' A' B' : Presentation S}
  {f : Hom H.toDiagram A.toDiagram} {g : Hom H.toDiagram B.toDiagram}
  {f' : Hom H'.toDiagram A'.toDiagram} {g' : Hom H'.toDiagram B'.toDiagram}

structure SpanMap (f : Hom H.toDiagram A.toDiagram) (g : Hom H.toDiagram B.toDiagram)
    (f' : Hom H'.toDiagram A'.toDiagram) (g' : Hom H'.toDiagram B'.toDiagram) where
  interface : Hom H.toDiagram H'.toDiagram
  left : Hom A.toDiagram A'.toDiagram
  right : Hom B.toDiagram B'.toDiagram
  left_comm : left.comp f = f'.comp interface
  right_comm : right.comp g = g'.comp interface

def SpanMap.induced (m : SpanMap f g f' g') :
    Hom (presentation f g).toDiagram (presentation f' g').toDiagram :=
  glue ((Pushout.left f' g').comp m.left) ((Pushout.right f' g').comp m.right) (by
    rw [Hom.comp_assoc, Hom.comp_assoc, m.left_comm, m.right_comm,
      ← Hom.comp_assoc, ← Hom.comp_assoc, commutes])

/-- Require identical values and occurrence witnesses throughout the interface. -/
abbrev Compatible (f : Hom H.toDiagram A.toDiagram) (g : Hom H.toDiagram B.toDiagram)
    (M : Model S) :=
  {pq : Assignment A M × Assignment B M // pq.1.restrict f = pq.2.restrict g}

def SpanMap.pullbackPair (m : SpanMap f g f' g') {M : Model S}
    (p : Compatible f' g' M) : Compatible f g M :=
  ⟨(p.val.1.restrict m.left, p.val.2.restrict m.right), by
    change (p.val.1.restrict m.left).restrict f = (p.val.2.restrict m.right).restrict g
    rw [← Assignment.restrict_comp, ← Assignment.restrict_comp, m.left_comm, m.right_comm,
      Assignment.restrict_comp, Assignment.restrict_comp, p.property]⟩

theorem SpanMap.assignmentEquiv_natural (m : SpanMap f g f' g') {M : Model S}
    (k : Assignment (presentation f' g') M) :
    assignmentEquiv f g M (k.restrict m.induced) =
      m.pullbackPair (assignmentEquiv f' g' M k) := by
  apply Subtype.ext
  apply Prod.ext
  · change (k.restrict m.induced).restrict (Pushout.left f g) =
      (k.restrict (Pushout.left f' g')).restrict m.left
    rw [← Assignment.restrict_comp, SpanMap.induced, glue_left, Assignment.restrict_comp]
  · change (k.restrict m.induced).restrict (Pushout.right f g) =
      (k.restrict (Pushout.right f' g')).restrict m.right
    rw [← Assignment.restrict_comp, SpanMap.induced, glue_right, Assignment.restrict_comp]

theorem SpanMap.assignmentEquiv_symm_natural (m : SpanMap f g f' g') {M : Model S}
    (p : Compatible f' g' M) :
    ((assignmentEquiv f' g' M).symm p).restrict m.induced =
      (assignmentEquiv f g M).symm (m.pullbackPair p) := by
  apply (assignmentEquiv f g M).injective
  rw [m.assignmentEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

section Boundary

variable {M : Model S} {I O P U V : Type*}

/-- The section comparison requires input agreement on compatible assignments. Readouts are paired. -/
def gluedSpan (i : Assignment A M → I) (o : Assignment A M → O)
    (p : Assignment B M → P) : BoundarySpan I (O × P) :=
  ⟨Assignment (presentation f g) M, fun k => i (k.restrict (Pushout.left f g)),
    fun k => (o (k.restrict (Pushout.left f g)), p (k.restrict (Pushout.right f g)))⟩

/-- Decompose a section into component sections matching pointwise on the interface. -/
def sectionEquiv (i : Assignment A M → I) (j : Assignment B M → I)
    (o : Assignment A M → O) (p : Assignment B M → P)
    (input_eq : ∀ q : Compatible f g M, i q.val.1 = j q.val.2) (d : U → I) :
    (gluedSpan (f := f) (g := g) i o p).Section d ≃
      {st : (BoundarySpan.mk _ i o).Section d × (BoundarySpan.mk _ j p).Section d //
        ∀ x : U, (st.1.val x).restrict f = (st.2.val x).restrict g} where
  toFun s :=
    let q x := assignmentEquiv f g M (s.val x)
    ⟨(⟨fun x => (q x).val.1, s.property⟩,
      ⟨fun x => (q x).val.2, funext fun x => (input_eq (q x)).symm.trans
        (congrFun s.property x)⟩), fun x => (q x).property⟩
  invFun st :=
    let q (x : U) : Compatible f g M :=
      ⟨(st.val.1.val x, st.val.2.val x), st.property x⟩
    ⟨fun x => (assignmentEquiv f g M).symm (q x), funext fun x =>
      (congrArg (fun q : Compatible f g M => i q.val.1)
        ((assignmentEquiv f g M).apply_symm_apply (q x))).trans
        (congrFun st.val.1.property x)⟩
  left_inv s := Subtype.ext (funext fun x => (assignmentEquiv f g M).symm_apply_apply (s.val x))
  right_inv st := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (funext fun x => congrArg (fun q : Compatible f g M => q.val.1)
        ((assignmentEquiv f g M).apply_symm_apply ⟨_, st.property x⟩))
    · exact Subtype.ext (funext fun x => congrArg (fun q : Compatible f g M => q.val.2)
        ((assignmentEquiv f g M).apply_symm_apply ⟨_, st.property x⟩))

variable (i : Assignment A M → I) (j : Assignment B M → I)
  (o : Assignment A M → O) (p : Assignment B M → P)
  (input_eq : ∀ q : Compatible f g M, i q.val.1 = j q.val.2) {d : V → I}

theorem sectionEquiv_restrict (s : (gluedSpan (f := f) (g := g) i o p).Section d) (k : U → V) :
    (sectionEquiv i j o p input_eq (d ∘ k) (s.restrict k)).val =
      ((sectionEquiv i j o p input_eq d s).val.1.restrict k,
        (sectionEquiv i j o p input_eq d s).val.2.restrict k) := rfl

theorem sectionEquiv_observe (s : (gluedSpan (f := f) (g := g) i o p).Section d) :
    s.observe = fun x => ((sectionEquiv i j o p input_eq d s).val.1.observe x,
      (sectionEquiv i j o p input_eq d s).val.2.observe x) := rfl

end Boundary

end Pushout

end Incidence
