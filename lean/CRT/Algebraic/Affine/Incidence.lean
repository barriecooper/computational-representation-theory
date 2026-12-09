module

public import CRT.Algebraic.Affine.Interface
public import CRT.Representations.Gluing.Composition

@[expose] public section

namespace Incidence.AffineGraph

def interfaceGraph (I : Type) : Graph I Empty :=
  ⟨Empty.elim, Empty.elim⟩

def interfacePresentation (I : Type) [Finite I] : Presentation signature :=
  (interfaceGraph I).presentation Empty.elim

def interfaceLeg [Finite I] [Finite V] [Finite E] (G : Graph V E) (b : C1 E) (k : I → V) :
    Hom (interfacePresentation I).toDiagram (G.presentation b).toDiagram where
  vertex _ := k
  occurrence _ e := e.val.elim
  port _ _ e := e.val.elim

section
variable {I L R EL ER : Type}
  [Finite I] [Finite L] [Finite R] [Finite EL] [Finite ER]
  (G : Graph (I ⊕ L) EL) (H : Graph (I ⊕ R) ER) (b : C1 EL) (c : C1 ER)

abbrev leftLeg := interfaceLeg G b (Sum.inl : I → I ⊕ L)
abbrev rightLeg := interfaceLeg H c (Sum.inl : I → I ⊕ R)

def leftInclusion :
    Hom (G.presentation b).toDiagram ((join G H).presentation (Sum.elim b c)).toDiagram where
  vertex _ := leftVertex
  occurrence _ e := ⟨.inl e.val, e.property⟩
  port r i e := by
    change leftVertex (G.endpoint e.val i) = (join G H).endpoint (.inl e.val) i
    unfold Graph.endpoint
    split <;> rfl

def rightInclusion :
    Hom (H.presentation c).toDiagram ((join G H).presentation (Sum.elim b c)).toDiagram where
  vertex _ := rightVertex
  occurrence _ e := ⟨.inr e.val, e.property⟩
  port r i e := by
    change rightVertex (H.endpoint e.val i) = (join G H).endpoint (.inr e.val) i
    unfold Graph.endpoint
    split <;> rfl

theorem incidence_commutes :
    (leftInclusion G H b c).comp (leftLeg G b) =
      (rightInclusion G H b c).comp (rightLeg H c) := by
  apply Hom.ext_components
  · rfl
  · funext r e
    exact e.val.elim

/-- Actual graph union realizes the vertices-only incidence pushout. -/
theorem incidence_existsUnique {X : Diagram signature}
    (p : Hom (G.presentation b).toDiagram X) (q : Hom (H.presentation c).toDiagram X)
    (h : p.comp (leftLeg G b) = q.comp (rightLeg H c)) :
    ∃! k : Hom ((join G H).presentation (Sum.elim b c)).toDiagram X,
      k.comp (leftInclusion G H b c) = p ∧ k.comp (rightInclusion G H b c) = q := by
  have shared (s : Unit) (i : I) : p.vertex s (.inl i) = q.vertex s (.inl i) :=
    congrArg (fun k => k.vertex s i) h
  let vertex (s : Unit) : JoinedVertex I L R → X.Vertex s :=
    Sum.elim (p.vertex s ∘ Sum.inl)
      (Sum.elim (p.vertex s ∘ Sum.inr) (q.vertex s ∘ Sum.inr))
  have leftVertex_eq (s : Unit) (v : I ⊕ L) : vertex s (leftVertex v) = p.vertex s v := by
    cases v <;> rfl
  have rightVertex_eq (s : Unit) (v : I ⊕ R) : vertex s (rightVertex v) = q.vertex s v := by
    cases v with
    | inl i => exact shared s i
    | inr _ => rfl
  let occurrence (r : F₂)
      (e : ((join G H).presentation (Sum.elim b c)).Occurrence r) : X.Occurrence r :=
    match he : e.val with
    | .inl l => p.occurrence r ⟨l, by
      have h := e.property
      change Sum.elim b c e.val = r at h
      rw [he] at h
      exact h⟩
    | .inr r' => q.occurrence r ⟨r', by
      have h := e.property
      change Sum.elim b c e.val = r at h
      rw [he] at h
      exact h⟩
  have leftOccurrence_eq (r : F₂) (e : (G.presentation b).Occurrence r) :
      occurrence r ((leftInclusion G H b c).occurrence r e) = p.occurrence r e := rfl
  have rightOccurrence_eq (r : F₂) (e : (H.presentation c).Occurrence r) :
      occurrence r ((rightInclusion G H b c).occurrence r e) = q.occurrence r e := rfl
  let joinedHom : Hom ((join G H).presentation (Sum.elim b c)).toDiagram X :=
    { vertex := vertex
      occurrence := occurrence
      port := fun r i ⟨e, he⟩ => by
        cases e with
        | inl l =>
          let occ : (G.presentation b).Occurrence r := ⟨l, he⟩
          change vertex () (((join G H).presentation (Sum.elim b c)).port r i
              ((leftInclusion G H b c).occurrence r occ)) = _
          rw [← (leftInclusion G H b c).port]
          exact (leftVertex_eq () _).trans (p.port r i occ)
        | inr r' =>
          let occ : (H.presentation c).Occurrence r := ⟨r', he⟩
          change vertex () (((join G H).presentation (Sum.elim b c)).port r i
              ((rightInclusion G H b c).occurrence r occ)) = _
          rw [← (rightInclusion G H b c).port]
          exact (rightVertex_eq () _).trans (q.port r i occ) }
  have left : joinedHom.comp (leftInclusion G H b c) = p :=
    Hom.ext_components (funext fun s => funext (leftVertex_eq s)) (funext fun r =>
      funext (leftOccurrence_eq r))
  have right : joinedHom.comp (rightInclusion G H b c) = q :=
    Hom.ext_components (funext fun s => funext (rightVertex_eq s)) (funext fun r =>
      funext (rightOccurrence_eq r))
  refine ⟨joinedHom, ⟨left, right⟩, fun k hk => ?_⟩
  have l := hk.1.trans left.symm
  have r := hk.2.trans right.symm
  apply Hom.ext_components
  · funext s v
    rcases v with i | (x | y)
    · exact congrArg (fun a => a.vertex s (.inl i)) l
    · exact congrArg (fun a => a.vertex s (.inr x)) l
    · exact congrArg (fun a => a.vertex s (.inr y)) r
  · funext label e
    obtain ⟨e, he⟩ := e
    cases e with
    | inl x => exact congrArg (fun a => a.occurrence label ⟨x, he⟩) l
    | inr y => exact congrArg (fun a => a.occurrence label ⟨y, he⟩) r

/-- The assignment pullback of the actual union, for an arbitrary incidence model. -/
noncomputable def incidenceAssignmentEquiv (M : Model signature) :
    Assignment ((join G H).presentation (Sum.elim b c)) M ≃
      Pushout.Compatible (leftLeg G b) (rightLeg H c) M where
  toFun a := ⟨(a.restrict (leftInclusion G H b c), a.restrict (rightInclusion G H b c)), by
    rw [← Assignment.restrict_comp, ← Assignment.restrict_comp, incidence_commutes]⟩
  invFun p := (incidence_existsUnique G H b c p.val.1 p.val.2 p.property).exists.choose
  left_inv a := by
    have hcomm : (a.restrict (leftInclusion G H b c)).restrict (leftLeg G b) =
        (a.restrict (rightInclusion G H b c)).restrict (rightLeg H c) := by
      rw [← Assignment.restrict_comp, ← Assignment.restrict_comp, incidence_commutes]
    let h := incidence_existsUnique G H b c
      (a.restrict (leftInclusion G H b c)) (a.restrict (rightInclusion G H b c)) hcomm
    exact h.unique h.exists.choose_spec ⟨rfl, rfl⟩
  right_inv p := by
    have hp := (incidence_existsUnique G H b c p.val.1 p.val.2 p.property).exists.choose_spec
    exact Subtype.ext (Prod.ext hp.1 hp.2)

theorem obstruction_zero_iff_incidence (x : G.Solution b) (y : H.Solution c) :
    obstruction G H x y = 0 ↔ Nonempty (Pushout.Compatible (leftLeg G b) (rightLeg H c) model) := by
  rw [obstruction_zero_iff_global, Graph.class_eq_zero_iff]
  let e := ((join G H).solutionEquivAssignment (Sum.elim b c)).trans
    (incidenceAssignmentEquiv G H b c model)
  exact ⟨fun ⟨z⟩ => ⟨e z⟩, fun ⟨p⟩ => ⟨e.symm p⟩⟩

#print axioms incidence_existsUnique
#print axioms incidenceAssignmentEquiv

end
end Incidence.AffineGraph
