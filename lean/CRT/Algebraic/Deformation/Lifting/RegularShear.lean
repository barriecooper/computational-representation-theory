module

public import CRT.Algebraic.Deformation.Lifting.RadicalAction

/-!
# A diagonal deformation of the regular square-zero action

In the basis consisting of the unit and a radical basis, the nilpotent
part is supported on the unit column. A single shear supplies the residual
eigenline for all coefficient combinations at once.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.RegularShear
open Matrix Module
variable {t : ℕ} (o : Fin t)

/-- Keep the radical coordinates and set the unit entry to zero. -/
def tail (u : Fin t → ℂ) (i : Fin t) := if i = o then 0 else u i

/-- The radical acts only on the unit. -/
def column : (Fin t → ℂ) →ₗ[ℂ] Sq t where
  toFun u := Matrix.of fun i j => if j = o then tail o u i else 0
  map_add' u v := by ext i j; simp [tail]; split_ifs <;> simp
  map_smul' c u := by ext i j; simp [tail]

/-- The undoubled regular action. -/
def base : RadicalAction t t o where
  N := column o
  unit := by
    ext i j
    by_cases e : i = o <;> simp [column,tail,e]
  zero u v := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases e : l = o <;> simp [column,tail,e]

/-- Acting on the unit reads all coordinates. -/
theorem recover (u : Fin t → ℂ) (i : Fin t) : (base o).act u i o = u i := by
  by_cases e : i = o <;> simp [RadicalAction.formula,base,column,tail,e]

/-- Multiplication on the regular module uses exactly the abstract law. -/
theorem regular (u v : Fin t → ℂ) :
    (base o).act u *ᵥ v = RadicalAction.law o u v := by
  funext i
  have h := congrArg (fun M : Sq t => M i o) ((base o).product u v)
  simpa only [recover,Matrix.mul_apply,mulVec,dotProduct] using h.symm

/-- Ones in the radical part of the distinguished column. -/
def S := column o 1

/-- The shear and the shear of opposite parameter are inverse. -/
def shear (z : ℂ) := (1 : Sq t) + z • S o

/-- Square-zero makes inversion linear in the shear parameter. -/
theorem inverse (z : ℂ) : shear o z * shear o (-z) = 1 := by
  have hz : S o * S o = 0 := (base o).zero 1 1
  simp [shear,Matrix.add_mul,Matrix.mul_add,hz]

/-- The residual eigenvector has unit coordinate one and common
radical coordinate z. All other columns are unchanged. -/
theorem residual (z : ℂ) (i : Fin t) : shear o z i o = if i = o then 1 else z := by
  by_cases e : i = o <;> simp [shear,S,column,tail,e]

private theorem left (u) : S o * diagonal (tail o u) = 0 := by
  ext i j
  by_cases e : j = o <;> simp [mul_diagonal,S,column,tail,e]

private theorem right (u) : diagonal (tail o u) * S o = column o u := by
  ext i j
  by_cases e : i = o <;> by_cases h : j = o <;> simp [diagonal_mul,S,column,tail,e,h]

/-- Eigenvalues of one perturbed linear combination. -/
def weights (z : ℂ) (u : Fin t → ℂ) := u o • (1 : Fin t → ℂ) + z • tail o u

/-- The same two inverse matrices work for every combination. -/
theorem diagonalize (z : ℂ) (hz : z ≠ 0) (u : Fin t → ℂ) :
    shear o (-z⁻¹) * diagonal (weights o z u) * shear o z⁻¹ =
      (base o).act u + z • diagonal (tail o u) := by
  have inv : shear o (-z⁻¹) * shear o z⁻¹ = 1 := by simpa using inverse o (-z⁻¹)
  have h : shear o (-z⁻¹) * diagonal (tail o u) = diagonal (tail o u) := by
    simp [shear,Matrix.add_mul,left]
  have add : diagonal (weights o z u) = diagonal (u o • (1 : Fin t → ℂ)) + diagonal (z • tail o u) :=
    (diagonal_add _ _).symm
  rw [add,diagonal_smul,diagonal_smul,diagonal_one',
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,h,Matrix.add_mul,
    Matrix.smul_mul,inv,Matrix.smul_mul]
  rw [shear,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,right,smul_add,
    smul_inv_smul₀ hz,RadicalAction.formula]
  change _ = u o • (1 : Sq t) + column o u + _
  abel

end Incidence.BilinearTensor.RegularShear
