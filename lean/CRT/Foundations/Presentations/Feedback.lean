module

public import CRT.Foundations.Presentations.Cost

@[expose] public section

namespace Incidence.Feedback

/-- Generate only the identifications prescribed by the two interface maps. -/
inductive Identifies {I V : Type*} (f g : I → V) : V → V → Prop
  | pair (i : I) : Identifies f g (f i) (g i)

universe u h a x

variable {S : Signature.{u}} {H : Presentation.{u,h} S} {A : Presentation.{u,a} S}
  {X : Diagram.{u,x} S}

/-- Identify the two images of the interface inside a single presentation.
A discrete interface leaves occurrences unchanged up to their quotient equivalence. -/
def close (f g : Hom H.toDiagram A.toDiagram) : Presentation.{u,a} S where
  Vertex s := Quot (Identifies (f.vertex s) (g.vertex s))
  Occurrence r := Quot (Identifies (f.occurrence r) (g.occurrence r))
  port r i := Quot.lift (fun e => Quot.mk _ (A.port r i e)) (by
    intro _ _ he
    cases he with
    | pair e =>
      rw [← f.port, ← g.port]
      exact Quot.sound (.pair (H.port r i e)))
  finiteVertex s := by
    let := A.finiteVertex s
    exact Finite.of_surjective (Quot.mk _) Quot.exists_rep
  finiteOccurrence r := by
    let := A.finiteOccurrence r
    exact Finite.of_surjective (Quot.mk _) Quot.exists_rep

def quotient (f g : Hom H.toDiagram A.toDiagram) :
    Hom A.toDiagram (close f g).toDiagram :=
  ⟨fun _ => Quot.mk _, fun _ => Quot.mk _, fun _ _ _ => rfl⟩

theorem quotient_surjective (f g : Hom H.toDiagram A.toDiagram) :
    (quotient f g).Surjective :=
  ⟨fun _ => Quot.exists_rep, fun _ => Quot.exists_rep⟩

theorem quotient_comp (f g : Hom H.toDiagram A.toDiagram) :
    (quotient f g).comp f = (quotient f g).comp g :=
  Hom.ext_components (funext fun _ => funext fun i => Quot.sound (.pair i))
    (funext fun _ => funext fun i => Quot.sound (.pair i))

variable {f g : Hom H.toDiagram A.toDiagram}

/-- Descend an agreeing map on all wires and occurrences. -/
def descend (p : Hom A.toDiagram X) (hp : p.comp f = p.comp g) :
    Hom (close f g).toDiagram X where
  vertex s := Quot.lift (p.vertex s) (by
    intro _ _ h
    cases h with
    | pair i => exact congrArg (fun k => k.vertex s i) hp)
  occurrence r := Quot.lift (p.occurrence r) (by
    intro _ _ h
    cases h with
    | pair i => exact congrArg (fun k => k.occurrence r i) hp)
  port r i e := Quot.inductionOn e (p.port r i)

@[simp] theorem descend_quotient (p : Hom A.toDiagram X) (hp : p.comp f = p.comp g) :
    (descend p hp).comp (quotient f g) = p :=
  Hom.ext_components rfl rfl

theorem hom_ext {p q : Hom (close f g).toDiagram X}
    (h : p.comp (quotient f g) = q.comp (quotient f g)) : p = q := by
  apply Hom.ext_components
  · funext s v
    exact Quot.inductionOn v fun v => congrArg (fun k => k.vertex s v) h
  · funext r e
    exact Quot.inductionOn e fun e => congrArg (fun k => k.occurrence r e) h

theorem existsUnique_descend (p : Hom A.toDiagram X) (hp : p.comp f = p.comp g) :
    ∃! q : Hom (close f g).toDiagram X, q.comp (quotient f g) = p :=
  ⟨descend p hp, descend_quotient p hp, fun _ h => hom_ext (h.trans (descend_quotient p hp).symm)⟩

/-- Closed assignments retain the agreeing open assignment, including witnesses. -/
def assignmentEquiv (f g : Hom H.toDiagram A.toDiagram) (M : Model.{u,x} S) :
    Assignment (close f g) M ≃ {p : Assignment A M // p.restrict f = p.restrict g} where
  toFun q := ⟨q.restrict (quotient f g), by
    rw [← Assignment.restrict_comp, ← Assignment.restrict_comp, quotient_comp]⟩
  invFun p := descend p.val p.property
  left_inv _ := hom_ext (descend_quotient _ _)
  right_inv p := Subtype.ext (descend_quotient p.val p.property)

/-- Postcomposing the model map commutes with taking the agreeing assignment. -/
theorem assignment_natural {Y : Model S} (m : Hom X Y)
    (p : Assignment (close f g) X) :
    ((assignmentEquiv f g Y) (m.comp p)).val =
      m.comp ((assignmentEquiv f g X) p).val :=
  Hom.ext_components rfl rfl

variable {K : Presentation S}

/-- Close a second interface after transporting its two maps through the first quotient. -/
def closeNext (f g : Hom H.toDiagram A.toDiagram)
    (i j : Hom K.toDiagram A.toDiagram) : Presentation.{u,a} S :=
  close ((quotient f g).comp i) ((quotient f g).comp j)

def quotientNext (f g : Hom H.toDiagram A.toDiagram)
    (i j : Hom K.toDiagram A.toDiagram) :
    Hom A.toDiagram (closeNext f g i j).toDiagram :=
  (quotient ((quotient f g).comp i) ((quotient f g).comp j)).comp (quotient f g)

private theorem comp_assoc {D E F G : Diagram S}
    (r : Hom F G) (q : Hom E F) (p : Hom D E) :
    (r.comp q).comp p = r.comp (q.comp p) :=
  Hom.ext_components rfl rfl

/-- The successive quotient represents both agreement conditions simultaneously.
The interface images may overlap, and the order therefore need not be chosen
by a disjointness convention. -/
def assignmentEquivNext (f g : Hom H.toDiagram A.toDiagram)
    (i j : Hom K.toDiagram A.toDiagram) (M : Model S) :
    Assignment (closeNext f g i j) M ≃
      {p : Assignment A M // p.comp f = p.comp g ∧ p.comp i = p.comp j} where
  toFun q := ⟨q.comp (quotientNext f g i j), by
    constructor
    · let r := quotient ((quotient f g).comp i) ((quotient f g).comp j)
      exact congrArg (fun t => (q.comp r).comp t) (quotient_comp f g)
    · exact congrArg (fun t => q.comp t)
        (quotient_comp ((quotient f g).comp i) ((quotient f g).comp j))⟩
  invFun p := descend (descend p.val p.property.1) (by
    rw [← comp_assoc, ← comp_assoc, descend_quotient]
    exact p.property.2)
  left_inv q := by
    apply hom_ext
    rw [descend_quotient]
    apply hom_ext
    rw [descend_quotient]
    rfl
  right_inv p := by
    apply Subtype.ext
    change (descend (descend p.val _) _).comp (quotientNext f g i j) = p.val
    rw [quotientNext, ← comp_assoc, descend_quotient, descend_quotient]

/-- Canonical comparison of the two closing orders, retaining the full assignment. -/
def closeOrderEquiv (f g : Hom H.toDiagram A.toDiagram)
    (i j : Hom K.toDiagram A.toDiagram) (M : Model S) :
    Assignment (closeNext f g i j) M ≃ Assignment (closeNext i j f g) M :=
  (assignmentEquivNext f g i j M).trans
    ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans (assignmentEquivNext i j f g M).symm)

theorem storedCost_le (w : Weights S) (f g : Hom H.toDiagram A.toDiagram) :
    storedCost w (close f g) ≤ storedCost w A :=
  storedCost_le_of_surjective w (quotient f g) (quotient_surjective f g)

end Incidence.Feedback
