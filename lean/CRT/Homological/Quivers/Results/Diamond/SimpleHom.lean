module

public import CRT.Homological.Quivers.Results.Diamond.TerminalResolutions
public import CRT.Homological.ColumnHom

@[expose] public section

namespace Incidence.DiamondRepresentation

theorem familyColumnHom_values (a : ℂ) (i j : Fin 4) :
    ∀ z : ℂ, familyDiagonal a j (familyVertex a i) * z = z ↔ (j ≠ i → z = 0) := by
  intro z
  rw [imageDiagonal_vertex]
  by_cases h : j = i <;> simp [h, eq_comm]

theorem imageColumnHom_values (i j : Fin 4) :
    ∀ z : ℂ, imageDiagonal 0 j (zeroVertex i) * z = z ↔ (j ≠ i → z = 0) :=
  familyColumnHom_values 0 i j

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
