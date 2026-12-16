module

public import CRT.Boolean.Quadratic.Scalar

/-!
# First-order incidence at a marked isotropic subspace

The coefficient of the graph parameter is computed before specializing it
to a field element. The target is the ambient space of evaluation tables.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V ι : Type} [AddCommGroup V] [Module F V]

abbrev Family (ι V : Type) [AddCommGroup V] [Module F V] := ι → V →ₗ[F] Dual F V

/-- Linearized restriction on graph representatives. -/
def tangent (B : Family ι V) (U : Submodule F V) :
    (U →ₗ[F] V) →ₗ[F] (ι → U → U → F) where
  toFun p i x y := B i (p x) y + B i x (p y)
  map_add' p r := by
    funext i x y
    simp only [LinearMap.add_apply, map_add, Pi.add_apply]
    abel
  map_smul' c p := by
    funext i x y
    simp [mul_add]

variable (B D : Family ι V) (U : Submodule F V)

/-- Polynomial graph identity, retaining higher terms separately.
The two displayed coefficients are valid even over a two-element field. -/
theorem graph_expansion (p : U →ₗ[F] V) (i : ι) (x y : U) (t : F) :
    let X := (x : V) + t • p x
    let Y := (y : V) + t • p y
    B i X Y + t * D i X Y =
      B i x y + t * (tangent B U p i x y + D i x y) +
      t*t * (B i (p x) (p y) + tangent D U p i x y + t * D i (p x) (p y)) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, tangent, LinearMap.coe_mk, AddHom.coe_mk, mul_add, mul_assoc]
  abel

theorem lift_independent (iso : ∀ i, ∀ x y : U, B i x y = 0)
    (p r : U →ₗ[F] V) (e : U.mkQ.comp p = U.mkQ.comp r) :
    tangent B U p = tangent B U r := by
  have m (x : U) : p x - r x ∈ U :=
    (Submodule.Quotient.eq U).mp (DFunLike.congr_fun e x)
  have z : tangent B U (p-r) = 0 := by
    funext i x y
    exact (congrArg₂ (· + ·) (iso i ⟨_,m x⟩ y) (iso i x ⟨_,m y⟩)).trans (add_zero _)
  rwa [map_sub, sub_eq_zero] at z

/-- Every quotient-valued graph direction admits a representative. -/
theorem graph_lift (p : U →ₗ[F] V ⧸ U) : ∃ r : U →ₗ[F] V, U.mkQ.comp r = p := by
  obtain ⟨s,h⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  exact ⟨s.comp p,by rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]⟩

def restricted : ι → U → U → F := fun i x y => D i x y
/-- Bilinear evaluation on constant and infinitesimal coefficients,
discarding terms containing two infinitesimals. -/
def jet (B D : V →ₗ[F] Dual F V) (x y : V × V) : F × F :=
  (B x.1 y.1, B x.2 y.1 + B x.1 y.2 + D x.1 y.1)

theorem fixed_kernel (iso : ∀ i, ∀ x y : U, B i x y = 0) (p : U →ₗ[F] V) :
    (∀ i, ∀ x y : U, jet (B i) 0 (x,p x) (y,p y) = 0) ↔
      p ∈ (tangent B U).ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext i x y
    simpa [jet, tangent] using congrArg Prod.snd (h i x y)
  intro h i x y
  have e := congrFun (congrFun (congrFun h i) x) y
  simp [jet, iso, show B i (p x) y + B i x (p y) = 0 from e]


/-- Moving the marked forms is unobstructed to first order exactly when
the restricted perturbation dies in the quotient by the graph image. -/
theorem obstruction :
    (∃ p, tangent B U p + restricted D U = 0) ↔
      (tangent B U).range.mkQ (restricted D U) = 0 := by
  change _ ↔ Submodule.Quotient.mk _ = (0 : _ ⧸ (tangent B U).range)
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨-p,by rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]⟩
  · rintro ⟨p,h⟩
    exact ⟨p,by rw [h, twice]⟩

end Incidence.BooleanQuadratic
