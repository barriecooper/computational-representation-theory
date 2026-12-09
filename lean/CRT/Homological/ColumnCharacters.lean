module

public import CRT.Homological.ProjectiveColumns
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace Incidence.DiamondRepresentation

/-- The one-dimensional module at a vertex, with action through its
diagonal character. The character is part of the type, so the different
vertex actions can coexist. -/
def DiagonalSimple (A : Type*) [Ring A] (_ : A →+* ℂ) := ℂ
deriving AddCommGroup

instance {A : Type*} [Ring A] (χ : A →+* ℂ) : Module A (DiagonalSimple A χ) :=
  show Module A ℂ from Module.compHom ℂ χ

theorem diagonalSimple_isSimple {A : Type*} [Ring A] (χ : A →+* ℂ)
    (hχ : Function.Surjective χ) : IsSimpleModule A (DiagonalSimple A χ) := by
  let : RingHomSurjective χ := ⟨hχ⟩
  let f : DiagonalSimple A χ →ₛₗ[χ] ℂ :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (f.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

def columnHead {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A) :
    regularColumn e →ₗ[A] DiagonalSimple A χ where
  toFun x := χ x.val
  map_add' x y := map_add χ x.val y.val
  map_smul' a x := map_mul χ a x.val

theorem columnHead_surjective {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A)
    (he : e * e = e) (hχ : χ e = 1) (h : Function.Surjective χ) :
    Function.Surjective (columnHead χ e) := by
  intro z
  obtain ⟨x, hx⟩ := h z
  refine ⟨regularProjection e he x, ?_⟩
  change χ (x * e) = z
  rw [map_mul, hχ, mul_one, hx]

end Incidence.DiamondRepresentation
