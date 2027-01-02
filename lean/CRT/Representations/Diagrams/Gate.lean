module

public import CRT.Representations.Diagrams.Ideal
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Testing a proposed change of representation

An extra linear gate can be checked locally, before changing the signature.
An intertwining change of coordinates with the same labels preserves the
whole contextual comparison. Installing new labels is a different operation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

/-- An extra gate of any arity descends uniquely exactly when it carries
invisible inputs into invisible outputs. No field assumption is needed. -/
theorem gate (hq : Function.Surjective q)
    (f : (power k W a).V →ₗ[k] (power k W b).V) :
    (∃! g : (power k U a).V →ₗ[k] (power k U b).V,
      ∀ x, g (wires q a x) = wires q b (f x)) ↔
      LinearMap.ker (wires q a) ≤ LinearMap.ker ((wires q b).comp f) := by
  constructor
  · rintro ⟨g,e,_⟩ x hx
    change wires q a x = 0 at hx
    change wires q b (f x) = 0
    rw [← e,hx,map_zero]
  · intro h
    let g := (wires q a).liftOfSurjective (wires_onto hq a) ⟨(wires q b).comp f,h⟩
    have e : ∀ x, g (wires q a x) = wires q b (f x) := by
      intro x
      exact LinearMap.equivOfSurjective_apply (wires_onto hq a) h
    refine ⟨g,e,fun j hj => LinearMap.ext fun y => ?_⟩
    obtain ⟨x,rfl⟩ := wires_onto hq a y
    exact (hj x).trans (e x).symm

/-- With unchanged labels, even an intertwiner that is not invertible
preserves scalar observations. In particular this covers basis changes. -/
theorem Respects.invariant (h : Respects M N q) (f g : Term k S I J a b) :
    Same M f g ↔ Same N f g := by
  have e (t : Term k S I J .unit .unit) : M.run t 1 = N.run t 1 := h.square t 1
  unfold Same
  simp only [e]

/-- One newly installed detecting label suffices to rule the state out of
every proper ideal, regardless of whether other invisible states remain. -/
theorem exposed {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {P : Model K S I J V} {L : Family P} (hl : L.Proper)
    (x : S) (j : J) (hit : P.unary j (P.state x) ≠ 0) : ¬ L.has (.put x) := by
  intro hx
  have e := Family.vanish hl hx .ident (.read j)
  change P.unary j ((1 : K) • P.state x) = 0 at e
  rw [one_smul] at e
  exact hit e

end Incidence.Diagrams
