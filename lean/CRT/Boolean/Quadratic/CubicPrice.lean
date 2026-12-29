module

public import CRT.Boolean.Quadratic.TurnChain

/-! # A two-thirds lower bound for cubic pencils

`third` counts polar images in the intersection of two row spaces.
The extra term from surviving directions cancels the rank deficiency
of their sum. Apply `price` to an arbitrary chronological realization.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs.Cubic
open Module Submodule Orbit PolarTurn
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {f h : V → F} {a : Quad f} {b : Quad h}
  {J : Dual F V →ₗ[F] Dual F V} {U : Submodule F V}
  (rot : Relation J) (link : ∀ x, J (form a x) = form b x) (inj : Function.Injective (form a))
include rot link inj

omit link inj [FiniteDimensional F V] in
/-- The inverse turn is I + J². -/
theorem returns : Returns J 2 := by
  intro A x h
  refine ⟨_,A.add_mem (h 0 (by decide)) (h 2 (by decide)),?_⟩
  change J (x + J (J x)) = x
  rw [map_add,rot,add_left_comm,twice,add_zero]

omit link inj rot [FiniteDimensional F V] in
private theorem sweep_eq : sweep J 2 = closure J := by
  funext A
  simp only [sweep,closure,hull,Submodule.map_sup,sup_assoc]

omit [FiniteDimensional F V] in
private theorem polar : PolarTurn a b J :=
  ⟨inj,fun _ _ e => inj (injective rot (by rw [link,link,e])),link⟩

/-- A jointly isotropic direction space whose annihilator spans through
two turns has dimension at most a third of the input dimension. -/
theorem third (full : closure J U.dualAnnihilator = ⊤)
    (i : U.map (form a) ≤ U.dualAnnihilator)
    (j : U.map (form b) ≤ U.dualAnnihilator) :
    3 * finrank F U ≤ finrank F V := by
  rw [← sweep_eq] at full
  have := (polar rot link inj).chainBound (k := 1) le_rfl (returns rot) full i j
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

/-- Every circuit pays for at least two thirds of the input dimension.
No conditions on intermediate degrees or on the chosen gate expressions. -/
theorem price {s : ℕ} (t : Computes false (pair f h) s) :
    2 * finrank F V ≤ 3*s := by
  have law : Scale (sweep J 2) 3 := by rw [sweep_eq]; exact scale rot
  exact (polar rot link inj).chainPrice (k := 1) le_rfl (returns rot) law t

end Incidence.BooleanQuadratic.Pairs.Cubic
