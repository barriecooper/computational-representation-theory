module

public import CRT.Homological.ColumnCharacters

@[expose] public section

namespace Incidence.DiamondRepresentation

/-- An actual module map from a regular column to a diagonal simple is
determined by its value on the vertex idempotent. -/
theorem columnHom_apply {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A) (he : e * e = e)
    (f : regularColumn e →ₗ[A] DiagonalSimple A χ) (x : regularColumn e) :
    (show ℂ from f x) = χ x.val * (show ℂ from f (columnGenerator e he)) := by
  have h := f.map_smul x.val (columnGenerator e he)
  rw [column_generated] at h
  exact h

def columnHomByValue {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A) (z : ℂ) :
    regularColumn e →ₗ[A] DiagonalSimple A χ where
  toFun x := χ x.val * z
  map_add' x y := by
    change χ (x.val + y.val) * z = χ x.val * z + χ y.val * z
    rw [map_add, add_mul]
  map_smul' a x := by
    change χ (a * x.val) * z = χ a * (χ x.val * z)
    rw [map_mul, mul_assoc]

def columnHomValues {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A) (he : e * e = e) :
    (regularColumn e →ₗ[A] DiagonalSimple A χ) ≃ {z : ℂ // χ e * z = z} where
  toFun f := ⟨f (columnGenerator e he), (columnHom_apply χ e he f (columnGenerator e he)).symm⟩
  invFun z := columnHomByValue χ e z.val
  left_inv f := by
    change columnHomByValue χ e (f (columnGenerator e he)) = f
    apply LinearMap.ext
    intro x
    exact (columnHom_apply χ e he f x).symm
  right_inv z := Subtype.ext z.property

theorem columnHom_rightMul_zero {A : Type*} [Ring A]
    (χ : A →+* ℂ) {e f : A} (hf : f * f = f)
    (g : regularColumn f →ₗ[A] DiagonalSimple A χ)
    (k : A) (hk : k * f = k) (hχ : χ k = 0) :
    g.comp (columnRightMul (e := e) k hk) = 0 := by
  apply LinearMap.ext
  intro x
  change g (columnRightMul k hk x) = 0
  have h := columnHom_apply χ f hf g (columnRightMul (e := e) k hk x)
  rw [columnRightMul_val, map_mul, hχ, mul_zero, zero_mul] at h
  exact h

end Incidence.DiamondRepresentation
