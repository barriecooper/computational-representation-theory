module

public import CRT.Algebraic.Deformation.Lifting.RegularShear

/-!
# Two copies of the regular action in a paired chart

Reindex block matrices in the order used by the mixed compiler. The same
chart compiles any list of coefficient vectors. Only the represented
matrices are required to have a limit.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.RegularShear
open Matrix Module Filter Topology
variable {t k : ℕ} (o : Fin t)

/-- Two identical diagonal blocks, indexed by the compiler's pair type. -/
def twins (M : Sq t) : Matrix (Double t) (Double t) ℂ := fromBlocks M 0 0 M

/-- Multiplication is blockwise. -/
theorem twins_mul (M N : Sq t) : twins M * twins N = twins (M*N) := by
  simp [twins,fromBlocks_multiply]

/-- Two copies in ordinary input coordinates. -/
def dup : Sq t →ₗ[ℂ] Sq (t+t) where
  toFun M := (twins M).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  map_add' M N := by
    have h : twins (M+N) = twins M + twins N := by simp [twins,fromBlocks_add]
    rw [h]; rfl
  map_smul' c M := by
    have h : twins (c • M) = c • twins M := by simp [twins,fromBlocks_smul]
    rw [h]; rfl

/-- Doubling preserves products. -/
theorem dup_mul (M N : Sq t) : dup M * dup N = dup (M*N) := by
  simp [dup,submatrix_mul_equiv,twins_mul]

/-- Doubling preserves the identity. -/
theorem dup_one : dup (1 : Sq t) = 1 := by
  simp [dup,twins,submatrix_one_equiv]

/-- The first block recovers the original matrix. -/
theorem dup_injective : Function.Injective (dup (t := t)) := by
  intro M N h
  ext i j
  have e := congrArg (fun A : Sq (t+t) =>
    A (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) h
  simpa [dup,twins] using e

/-- The doubled regular action of the local algebra. -/
def good : RadicalAction t (t+t) o where
  N := dup.comp (base o).N
  unit := by rw [LinearMap.comp_apply,(base o).unit,map_zero]
  zero u v := by rw [LinearMap.comp_apply,LinearMap.comp_apply,dup_mul,(base o).zero,map_zero]

/-- The full action is the direct sum of two regular copies. -/
theorem doubled (u) : (good o).act u = dup ((base o).act u) := by
  rw [RadicalAction.formula,RadicalAction.formula,map_add,map_smul,dup_one]
  rfl

/-- The doubled coordinates are faithful also in dimension one. -/
theorem faithful : Function.Injective (good o).act := by
  intro u v e
  rw [doubled,doubled] at e
  funext i
  simpa only [recover] using congrArg (fun M : Sq t => M i o) (dup_injective e)

/-- The approximation is affine in the perturbation, including at zero. -/
def deform (u : Fin k → Fin t → ℂ) (z : ℂ) (i : Fin k) :=
  (good o).act (u i) + z • dup (diagonal (tail o (u i)))

/-- Compile every nonzero perturbation using the exhibited common eigenbasis. -/
def paired (u : Fin k → Fin t → ℂ) (z : ℂ) (hz : z ≠ 0) :
    PairedChart (deform o u z) t where
  U := (twins (shear o (-z⁻¹))).submatrix finSumFinEquiv.symm id
  V := (twins (shear o z⁻¹)).submatrix id finSumFinEquiv.symm
  uv := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,twins_mul,
      show shear o (-z⁻¹) * shear o z⁻¹ = 1 by simpa using inverse o (-z⁻¹)]
    exact dup_one
  vu := by
    rw [submatrix_mul_equiv,twins_mul,inverse,submatrix_id_id]
    exact fromBlocks_one
  weights i := weights o z (u i)
  eqn i := by
    rw [deform,doubled,← map_smul,← map_add,← diagonalize o z hz]
    have h (w : Fin t → ℂ) : diagonal (repeated w) = twins (diagonal w) :=
      (fromBlocks_diagonal w w).symm
    simp only [model,LinearMap.coe_mk,AddHom.coe_mk,h,dup,← twins_mul]
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]

/-- Actual programs converge for any fixed list of linear combinations. -/
theorem approximate (u : Fin k → Fin t → ℂ) :
    (fun i => (good o).act (u i)) ∈ closure (programs (t+t) k t) := by
  have hc : Continuous (deform o u) := by
    unfold deform
    fun_prop
  have e : deform o u 0 = fun i => (good o).act (u i) := by funext i; simp [deform]
  rw [← e]
  apply mem_closure_of_tendsto (hc.continuousWithinAt (s := {0}ᶜ) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with z hz
  let p := paired o u z hz
  exact (paired_slices _).mpr ⟨p.U,p.V,p.weights,p.eqn⟩

end Incidence.BilinearTensor.RegularShear
