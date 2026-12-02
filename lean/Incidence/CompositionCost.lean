module

public import Incidence.Composition
public import Incidence.Cost
public import Incidence.PolynomialLocalGlobal
public import Incidence.HolomorphicSections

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

open Set
open scoped ENat

/-- The left executable template itself extends across the union. Equality
on the open overlap identifies the two computed polynomials. -/
theorem polynomial_within_union_of_overlap {U V : Set ℂ} {F : ℂ → ℂ} {n : ℕ}
    (ho : IsOpen (U ∩ V)) (hn : (U ∩ V).Nonempty)
    (hU : polynomialClass.Within U F n) (hV : ∃ t, polynomialClass.realizes t V F) :
    polynomialClass.Within (U ∪ V) F n := by
  obtain ⟨a, ha, hcost⟩ := hU
  obtain ⟨b, hb⟩ := hV
  cases a
  rename_i X instX a
  cases b
  rename_i Y instY b
  change EqOn a.evaluate F U at ha
  change EqOn b.evaluate F V at hb
  have eq : a.polynomial = b.polynomial :=
    polynomial_eq_of_open ho hn fun x hx => (ha hx.1).trans (hb hx.2).symm
  refine ⟨⟨X, a⟩, ?_, hcost⟩
  change EqOn a.evaluate F (U ∪ V)
  rintro x (hx | hx)
  · exact ha hx
  · exact (congrArg (fun p : Polynomial ℂ => p.eval x) eq).trans (hb hx)

theorem polynomial_intrinsic_union_of_overlap {U V : Set ℂ} {F : ℂ → ℂ} {n : ℕ}
    (ho : IsOpen (U ∩ V)) (hn : (U ∩ V).Nonempty)
    (hU : polynomialClass.intrinsic U F ≤ (n : ℕ∞))
    (hV : ∃ t, polynomialClass.realizes t V F) :
    polynomialClass.intrinsic (U ∪ V) F ≤ (n : ℕ∞) :=
  polynomialClass.intrinsic_le_iff.mpr
    (polynomial_within_union_of_overlap ho hn (polynomialClass.intrinsic_le_iff.mp hU) hV)

/-- Open-cover gluing for one fixed complex-coordinate readout. Agreement is
imposed on the lifts. Readout agreement follows by restriction of the glued lift. -/
theorem holomorphic_readout_gluing {ι : Type*} {p b F : ℂ → ℂ}
    (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection p (D i) (s i))
    (agree : ∀ i j, EqOn (s i) (s j) (D i ∩ D j))
    (observe : ∀ i, EqOn (b ∘ s i) F (D i)) :
    ∃ t, IsHolomorphicSection p (⋃ i, D i) t ∧ (∀ i, EqOn t (s i) (D i)) ∧
      EqOn (b ∘ t) F (⋃ i, D i) := by
  obtain ⟨t, ht, he, _⟩ := glue_holomorphic_sections D s ho hs agree
  refine ⟨t, ht, he, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (congrArg b (he i hi)).trans (observe i hi)

/-- Observable compatibility of the exponential readouts is automatic, but
the internal logarithm coordinates cannot meet the gluing hypothesis. -/
theorem log_readout_obstruction {ι : Type*} (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection Complex.exp (D i) (s i))
    (cover : (⋃ i, D i) = ({0}ᶜ : Set ℂ)) :
    (∀ i, EqOn (Complex.exp ∘ s i) id (D i)) ∧
      ¬ (∀ i j, EqOn (s i) (s j) (D i ∩ D j)) :=
  ⟨fun i _ hx => (hs i).2 hx, no_compatible_log_cover D s ho hs cover⟩

theorem log_uniform_budget_obstruction :
    let C := logIdentityClass false
    let D : Set ℂ := {0}ᶜ
    C.localCost D id = 2 ∧ C.intrinsic D id = 3 ∧ ¬ C.Within D id 2 := by
  refine ⟨logIdentity_localCost, logIdentity_globalCost, fun h => ?_⟩
  have hcut := (logIdentityClass false).intrinsic_le_iff.mpr h
  rw [logIdentity_globalCost] at hcut
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hcut

end Incidence
