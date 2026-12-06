module

public import Incidence.DiamondTerminalResolutions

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

theorem familyColumnHom_values (a : ℂ) (i j : Fin 4) :
    ∀ z : ℂ, familyDiagonal a j (familyVertex a i) * z = z ↔ (j ≠ i → z = 0) := by
  intro z
  rw [imageDiagonal_vertex]
  by_cases h : j = i <;> simp [h, eq_comm]

theorem imageColumnHom_values (i j : Fin 4) :
    ∀ z : ℂ, imageDiagonal 0 j (zeroVertex i) * z = z ↔ (j ≠ i → z = 0) :=
  familyColumnHom_values 0 i j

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

theorem familyHom_middle_zero (a : ℂ) (j : Fin 4)
    (g : FamilyColumn a 0 →ₗ[familyQuotient a] DiagonalSimple _ (familyDiagonal a j)) :
    g.comp (familyMiddleDifferential a) = 0 := by
  apply LinearMap.ext
  intro x
  have l := columnHom_rightMul_zero (familyDiagonal a j) (e := familyVertex a 1)
    (familyVertex_idempotent a 0) g
    (familySource a ![0, 1, 0, 0]).val
    ((mem_regularColumn _ _).1 (familySource a ![0, 1, 0, 0]).property)
    (by rw [show (familySource a ![0, 1, 0, 0]).val =
      familyLinear a (sourceColumn ![0, 1, 0, 0]) from rfl, familyDiagonal_coords]; fin_cases j <;> rfl)
  have r := columnHom_rightMul_zero (familyDiagonal a j) (e := familyVertex a 2)
    (familyVertex_idempotent a 0) g
    (familySource a ![0, 0, 1, 0]).val
    ((mem_regularColumn _ _).1 (familySource a ![0, 0, 1, 0]).property)
    (by rw [show (familySource a ![0, 0, 1, 0]).val =
      familyLinear a (sourceColumn ![0, 0, 1, 0]) from rfl, familyDiagonal_coords]; fin_cases j <;> rfl)
  change g (_ + _) = 0
  rw [map_add]
  exact (congrArg₂ (· + ·) (LinearMap.congr_fun l x.1) (LinearMap.congr_fun r x.2)).trans (zero_add 0)

theorem familyHom_relation_zero (a : ℂ) (j : Fin 4)
    (g : FamilyColumn a 1 × FamilyColumn a 2 →ₗ[familyQuotient a]
      DiagonalSimple _ (familyDiagonal a j)) :
    g.comp (familyRelationDifferential a) = 0 := by
  apply LinearMap.ext
  intro x
  let gL := g.comp (LinearMap.inl (familyQuotient a) (FamilyColumn a 1) (FamilyColumn a 2))
  let gR := g.comp (LinearMap.inr (familyQuotient a) (FamilyColumn a 1) (FamilyColumn a 2))
  have l := columnHom_rightMul_zero (familyDiagonal a j) (e := familyVertex a 3)
    (familyVertex_idempotent a 1) gL
    (familyLeft a ![0, a]).val
    ((mem_regularColumn _ _).1 (familyLeft a ![0, a]).property)
    (by rw [show (familyLeft a ![0, a]).val = familyLinear a (leftColumn ![0, a]) from rfl,
      familyDiagonal_coords]; fin_cases j <;> rfl)
  have r := columnHom_rightMul_zero (familyDiagonal a j) (e := familyVertex a 3)
    (familyVertex_idempotent a 2) gR
    (familyRight a ![0, 1]).val
    ((mem_regularColumn _ _).1 (familyRight a ![0, 1]).property)
    (by rw [show (familyRight a ![0, 1]).val = familyLinear a (rightColumn ![0, 1]) from rfl,
      familyDiagonal_coords]; fin_cases j <;> rfl)
  change g (familyRelationDifferential a x) = 0
  let y := familyRelationDifferential a x
  change g y = 0
  rw [show y = (y.1, 0) + (0, y.2) by simp, map_add]
  exact (congrArg₂ (· + ·) (LinearMap.congr_fun l x) (LinearMap.congr_fun r x)).trans (zero_add 0)

theorem imageHom_middle_zero (j : Fin 4)
    (g : ImageColumn 0 →ₗ[imageAlgebra (0 : ℂ)] DiagonalSimple _ (imageDiagonal 0 j)) :
    g.comp imageMiddleDifferential = 0 := by
  apply LinearMap.ext
  intro x
  have l := columnHom_rightMul_zero (imageDiagonal 0 j) (e := zeroVertex 1)
    (zeroVertex_idempotent 0) g
    (imageSource ![0, 1, 0, 0]).val
    ((mem_regularColumn _ _).1 (imageSource ![0, 1, 0, 0]).property)
    (by change familyDiagonal 0 j (familyLinear 0 (sourceColumn ![0, 1, 0, 0])) = 0
        rw [familyDiagonal_coords]
        fin_cases j <;> rfl)
  have r := columnHom_rightMul_zero (imageDiagonal 0 j) (e := zeroVertex 2)
    (zeroVertex_idempotent 0) g
    (imageSource ![0, 0, 1, 0]).val
    ((mem_regularColumn _ _).1 (imageSource ![0, 0, 1, 0]).property)
    (by change familyDiagonal 0 j (familyLinear 0 (sourceColumn ![0, 0, 1, 0])) = 0
        rw [familyDiagonal_coords]
        fin_cases j <;> rfl)
  change g (_ + _) = 0
  rw [map_add]
  exact (congrArg₂ (· + ·) (LinearMap.congr_fun l x.1) (LinearMap.congr_fun r x.2)).trans (zero_add 0)

end Incidence.DiamondRepresentation
