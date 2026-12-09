module

public import CRT.Homological.Quivers.Results.Diamond.SourceResolution
public import CRT.Homological.ProjectiveColumns
public import Mathlib.Algebra.Module.Projective

@[expose] public section

namespace Incidence.DiamondRepresentation

def vertexCoordinates (i : Fin 4) : QuotientCoordinates ℂ := (Pi.single i 1, 0, 0)

def familyVertex (a : ℂ) (i : Fin 4) : familyQuotient a :=
  familyLinear a (vertexCoordinates i)

def zeroVertex (i : Fin 4) : imageAlgebra (0 : ℂ) :=
  comparison 0 (familyVertex 0 i)

theorem vertexCoordinates_named :
    vertexCoordinates 0 = sourceColumn ![1, 0, 0, 0] ∧
    vertexCoordinates 1 = leftColumn ![1, 0] ∧
    vertexCoordinates 2 = rightColumn ![1, 0] ∧
    vertexCoordinates 3 = sinkColumn 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    all_goals try fin_cases i
    all_goals simp [vertexCoordinates, sourceColumn, leftColumn, rightColumn, sinkColumn]

theorem familyVertex_mul (a : ℂ) (i j : Fin 4) :
    familyVertex a i * familyVertex a j = if i = j then familyVertex a i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    rw [familyVertex, ← familyLinear_mul]
    congr 1
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
    · by_cases hk : k = i <;> simp [familyProduct, vertexCoordinates, Pi.single_apply, hk]
    · simp [familyProduct, vertexCoordinates]
    · simp [familyProduct, vertexCoordinates]
  · rw [ite_eq_right h, familyVertex, familyVertex, ← familyLinear_mul, ← map_zero (familyLinear a)]
    congr 1
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
    · by_cases hk : k = i
      · have hj : k ≠ j := fun he => h (hk.symm.trans he)
        simp [familyProduct, vertexCoordinates, Pi.single_apply, hj]
      · simp [familyProduct, vertexCoordinates, Pi.single_apply, hk]
    · simp [familyProduct, vertexCoordinates]
    · simp [familyProduct, vertexCoordinates]

theorem familyVertex_idempotent (a : ℂ) (i : Fin 4) :
    familyVertex a i * familyVertex a i = familyVertex a i := by simp [familyVertex_mul]

theorem zeroVertex_idempotent (i : Fin 4) : zeroVertex i * zeroVertex i = zeroVertex i := by
  rw [zeroVertex, ← map_mul, familyVertex_idempotent]

theorem familyVertices_sum (a : ℂ) : ∑ i, familyVertex a i = 1 := by
  simp only [familyVertex, ← map_sum]
  have h : ∑ i, vertexCoordinates i = (1, 0, 0) := by
    rw [Fin.sum_univ_four]
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · fin_cases i <;> simp [vertexCoordinates]
    · simp [vertexCoordinates]
    · simp [vertexCoordinates]
  rw [h]
  apply Subtype.ext
  rw [familyLinear_val]
  change pairLinear a (representatives (1, 0, 0)) = 1
  have ho : representatives (1, 0, 0) = (pathsOne : PathCoordinates) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ho]
  exact Prod.ext (action_one _) rightEdge_one

theorem zeroVertices_sum : ∑ i, zeroVertex i = 1 := by
  simp only [zeroVertex, ← map_sum, familyVertices_sum, map_one]

theorem zeroVertex_mul (i j : Fin 4) :
    zeroVertex i * zeroVertex j = if i = j then zeroVertex i else 0 := by
  change comparison 0 (familyVertex 0 i) * comparison 0 (familyVertex 0 j) = _
  rw [← map_mul, familyVertex_mul]
  by_cases h : i = j <;> simp [h, zeroVertex]

abbrev FamilyColumn (a : ℂ) (i : Fin 4) := regularColumn (familyVertex a i)
abbrev ImageColumn (i : Fin 4) := regularColumn (zeroVertex i)

theorem familyColumn_projective (a : ℂ) (i : Fin 4) :
    Module.Projective (familyQuotient a) (FamilyColumn a i) :=
  regularColumn_projective _ (familyVertex_idempotent a i)

theorem imageColumn_projective (i : Fin 4) :
    Module.Projective (imageAlgebra (0 : ℂ)) (ImageColumn i) :=
  regularColumn_projective _ (zeroVertex_idempotent i)

abbrev compareImageColumn (i : Fin 4) :
    FamilyColumn 0 i →ₛₗ[(comparison (0 : ℂ)).toRingHom] ImageColumn i :=
  compareColumn (comparison (0 : ℂ)).toRingHom (familyVertex 0 i)

theorem compareImageColumn_surjective (i : Fin 4) :
    Function.Surjective (compareImageColumn i) :=
  compareColumn_surjective _ (comparison_surjective (0 : ℂ)) _ (familyVertex_idempotent 0 i)

end Incidence.DiamondRepresentation
