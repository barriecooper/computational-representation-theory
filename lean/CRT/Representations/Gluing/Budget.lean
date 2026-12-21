module

public import CRT.Representations.Gluing.Composition
public import CRT.Foundations.Presentations.Cost
public import CRT.Representations.Sections.IntrinsicCost

/-!
# Charging a glued presentation

Fix the interface, observations and site tariff. Start with `composed_within`
to obtain a budgeted realisation from matching sections. The charge is
for the stored quotient diagram, without a transmission fee.
-/

@[expose] public section

namespace Incidence

namespace Pushout

variable {S : Signature} {H A B : Presentation S}
  {f : Hom H.toDiagram A.toDiagram} {g : Hom H.toDiagram B.toDiagram}
  {M : Model S} {I O P : Type*}

/-- The class fixes the composed syntax, model and boundary maps. Its sole
template realizes a function by an internal section over the specified set. -/
noncomputable def composedClass (w : Weights S) (i : Assignment A M → I)
    (o : Assignment A M → O) (p : Assignment B M → P) : WitnessClass I (O × P) where
  Template := Unit
  cost _ := storedCost w (presentation f g)
  realizes _ D F := ∃ s : (gluedSpan (f := f) (g := g) i o p).Section (Subtype.val : D → I),
    ∀ x : D, s.observe x = F x
  restrict {t U V F} h hg := by
    obtain ⟨s, hs⟩ := hg
    let incl (x : V) : U := ⟨x.val, h x.property⟩
    exact ⟨s.restrict incl, fun x => hs (incl x)⟩
  congr h hg := by
    obtain ⟨s, hs⟩ := hg
    exact ⟨s, fun x => (hs x).trans (h x.property)⟩

/-- Matching sections with the requested joint readout suffice at the stored budget. -/
theorem composed_within (w : Weights S) (i : Assignment A M → I) (j : Assignment B M → I)
    (o : Assignment A M → O) (p : Assignment B M → P)
    (input_eq : ∀ q : Compatible f g M, i q.val.1 = j q.val.2)
    {D : Set I} {F : I → O × P} {n : ℕ}
    (s : (BoundarySpan.mk _ i o).Section (Subtype.val : D → I))
    (t : (BoundarySpan.mk _ j p).Section (Subtype.val : D → I))
    (compatible : ∀ x, (s.val x).restrict f = (t.val x).restrict g)
    (readout : ∀ x : D, (s.observe x, t.observe x) = F x)
    (budget : storedCost w (presentation f g) ≤ n) :
    (composedClass (f := f) (g := g) w i o p).Within D F n := by
  let e := sectionEquiv i j o p input_eq (Subtype.val : D → I)
  let glued := e.symm ⟨(s, t), compatible⟩
  refine ⟨(), ⟨glued, ?_⟩, budget⟩
  intro x
  rw [sectionEquiv_observe i j o p input_eq]
  change ((e (e.symm ⟨(s, t), compatible⟩)).val.1.observe x,
    (e (e.symm ⟨(s, t), compatible⟩)).val.2.observe x) = F x
  rw [e.apply_symm_apply]
  exact readout x

/-- Reconciliation is agreement of the actual internal interface states. The
same constructed witness satisfies both the general bound and the injective
interface identity for its charged cost. -/
theorem composed_budget (w : Weights S) (i : Assignment A M → I) (j : Assignment B M → I)
    (o : Assignment A M → O) (p : Assignment B M → P)
    (input_eq : ∀ q : Compatible f g M, i q.val.1 = j q.val.2)
    {D : Set I} {F : I → O × P}
    (s : (BoundarySpan.mk _ i o).Section (Subtype.val : D → I))
    (t : (BoundarySpan.mk _ j p).Section (Subtype.val : D → I))
    (compatible : ∀ x, (s.val x).restrict f = (t.val x).restrict g)
    (readout : ∀ x : D, (s.observe x, t.observe x) = F x) :
    let C := composedClass (f := f) (g := g) w i o p
    C.Within D F (storedCost w A + storedCost w B) ∧
      ((∀ a, Function.Injective (g.vertex a)) →
       (∀ r, Function.Injective (g.occurrence r)) →
       C.Within D F (storedCost w A + storedCost w B - storedCost w H)) := by
  constructor
  · exact composed_within w i j o p input_eq s t compatible readout (storedCost_le f g w)
  · intro hv he
    apply composed_within w i j o p input_eq s t compatible readout
    have h := storedCost_add f g w hv he
    omega

end Pushout

end Incidence
