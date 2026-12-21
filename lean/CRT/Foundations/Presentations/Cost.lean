module

public import CRT.Foundations.Presentations.Pushout
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stored incidence cost

A tariff prices vertices by sort and occurrences by label. Shared vertices
are counted once. Compare presentations under one tariff, for example when
identifying two copies of a boundary. Runtime is a separate quantity.
-/

@[expose] public section

open scoped BigOperators

universe u h a b

namespace Incidence

/-- Natural storage charges per vertex and per occurrence, allowing zero. -/
structure Weights (S : Signature) where
  vertex : S.VSort → Nat
  occurrence : S.Label → Nat

/-- Each vertex and occurrence is counted once, regardless of its ports. -/
noncomputable def storedCost {S : Signature} (w : Weights S) (A : Presentation S) : Nat :=
  letI := S.finiteSort
  letI := S.finiteLabel
  letI := Fintype.ofFinite S.VSort
  letI := Fintype.ofFinite S.Label
  (∑ s, w.vertex s * Nat.card (A.Vertex s)) +
    ∑ r, w.occurrence r * Nat.card (A.Occurrence r)

variable {S : Signature.{u}} {H : Presentation.{u,h} S}
  {A : Presentation.{u,a} S} {B : Presentation.{u,b} S}

theorem storedCost_le_of_surjective (w : Weights S) (q : Hom A.toDiagram B.toDiagram)
    (hq : q.Surjective) : storedCost w B ≤ storedCost w A := by
  unfold storedCost
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun s _ => by
      let := A.finiteVertex s
      exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ (hq.1 s))
  · exact Finset.sum_le_sum fun r _ => by
      let := A.finiteOccurrence r
      exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ (hq.2 r))

namespace Pushout

private theorem card_quot_le {I X Y : Type*} [Finite X] [Finite Y]
    (f : I → X) (g : I → Y) :
    Nat.card (Quot (SpanIdentification f g)) ≤ Nat.card X + Nat.card Y := by
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_surjective (Quot.mk _) Quot.exists_rep

/-- Keep all left representatives and the right representatives outside the
interface image. Injectivity of the right leg makes the replacement unique. -/
private noncomputable def quotientEquiv {I X Y : Type*}
    (f : I → X) (g : I → Y) (hg : Function.Injective g) :
    Quot (SpanIdentification f g) ≃ X ⊕ {y // y ∉ Set.range g} := by
  classical
  let e := Equiv.ofInjective g hg
  let repr (y : Y) : X ⊕ {y // y ∉ Set.range g} :=
    if hy : y ∈ Set.range g then .inl (f (e.symm ⟨y, hy⟩)) else .inr ⟨y, hy⟩
  have onImage (i : I) : repr (g i) = .inl (f i) := by
    simp [repr, e]
  refine
    { toFun := Quot.lift (Sum.elim Sum.inl repr) ?_
      invFun := Sum.elim (fun x => Quot.mk _ (.inl x)) (fun y => Quot.mk _ (.inr y.val))
      left_inv := ?_
      right_inv := ?_ }
  · intro _ _ identification
    cases identification with
    | glue i => exact (onImage i).symm
  · intro q
    induction q using Quot.inductionOn with
    | _ z =>
      cases z with
      | inl x => rfl
      | inr y =>
        by_cases hy : y ∈ Set.range g
        · obtain ⟨i, rfl⟩ := hy
          change Sum.elim _ _ (repr (g i)) = _
          rw [onImage i]
          exact Quot.sound (.glue i)
        · change Sum.elim _ _ (repr y) = _
          simp only [repr, dite_eq_right hy, Sum.elim_inr]
  · intro z
    cases z with
    | inl x => rfl
    | inr y =>
      change repr y.val = .inr y
      simp only [repr, dite_eq_right y.property]

private theorem card_quot_add {I X Y : Type*} [Finite I] [Finite X] [Finite Y]
    (f : I → X) (g : I → Y) (hg : Function.Injective g) :
    Nat.card (Quot (SpanIdentification f g)) + Nat.card I = Nat.card X + Nat.card Y := by
  classical
  have partition := Nat.card_congr (Equiv.sumCompl (· ∈ Set.range g))
  rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective g hg)] at partition
  rw [Nat.card_congr (quotientEquiv f g hg), Nat.card_sum, ← partition]
  ac_rfl

variable (f : Hom H.toDiagram A.toDiagram) (g : Hom H.toDiagram B.toDiagram)

theorem card_vertex_add (s : S.VSort) (hg : Function.Injective (g.vertex s)) :
    Nat.card ((presentation f g).Vertex s) + Nat.card (H.Vertex s) =
      Nat.card (A.Vertex s) + Nat.card (B.Vertex s) := by
  let := H.finiteVertex s
  let := A.finiteVertex s
  let := B.finiteVertex s
  exact card_quot_add _ _ hg

theorem card_occurrence_add (r : S.Label) (hg : Function.Injective (g.occurrence r)) :
    Nat.card ((presentation f g).Occurrence r) + Nat.card (H.Occurrence r) =
      Nat.card (A.Occurrence r) + Nat.card (B.Occurrence r) := by
  let := H.finiteOccurrence r
  let := A.finiteOccurrence r
  let := B.finiteOccurrence r
  exact card_quot_add _ _ hg

theorem storedCost_le (w : Weights S) :
    storedCost w (presentation f g) ≤ storedCost w A + storedCost w B := by
  unfold storedCost
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Nat.add_le_add
  · refine Finset.sum_le_sum fun s _ => ?_
    rw [← Nat.mul_add]
    let := A.finiteVertex s
    let := B.finiteVertex s
    exact Nat.mul_le_mul_left _ (card_quot_le (f.vertex s) (g.vertex s))
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [← Nat.mul_add]
    let := A.finiteOccurrence r
    let := B.finiteOccurrence r
    exact Nat.mul_le_mul_left _ (card_quot_le (f.occurrence r) (g.occurrence r))

/-- The interface discount already holds when the right leg is injective
componentwise. In particular it holds for two componentwise injective legs. -/
theorem storedCost_add (w : Weights S)
    (hv : ∀ s, Function.Injective (g.vertex s))
    (he : ∀ r, Function.Injective (g.occurrence r)) :
    storedCost w (presentation f g) + storedCost w H = storedCost w A + storedCost w B := by
  unfold storedCost
  conv_lhs => rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  simp only [← Finset.sum_add_distrib, ← Nat.mul_add]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by rw [card_vertex_add f g s (hv s)]
  · exact Finset.sum_congr rfl fun r _ => by rw [card_occurrence_add f g r (he r)]

end Pushout
end Incidence
