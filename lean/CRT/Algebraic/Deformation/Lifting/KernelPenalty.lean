module

public import CRT.Algebraic.Deformation.Lifting.PenaltyRelation
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction

/-!
# Projection penalties with a prescribed kernel
Reconstruction supplies the lift used by both correction estimates.
-/

@[expose] public section

namespace Incidence.Linearized.OperatorRelation

open Filter
open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Add a scalar multiple of the constraint operator to the background. -/
def kernelPenalty (B T : V →ₗ[ℝ] V) (t : ℝ) : V →ₗ[ℝ] V := B + t • T

/-- Reconstruct the displacement from the reaction using the inverse on the range. -/
def inverseError (B T : V →ₗ[ℝ] V) (p : Phase V) : Phase V :=
  let r := (reconstruct T (p.snd-B p.fst)).val
  WithLp.toLp 2 (r,B r)

omit [FiniteDimensional ℝ V] in
/-- The sum of the symmetric background and scaled symmetric penalty is symmetric. -/
theorem kernelPenalty_symmetric (B T : V →ₗ[ℝ] V) (hB : B.IsSymmetric) (hT : T.IsSymmetric)
    (t : ℝ) : (kernelPenalty B T t).IsSymmetric := by
  intro x y
  change ⟪B x+t • T x,y⟫ = ⟪x,B y+t • T y⟫
  rw [inner_add_left,inner_add_right,hB x y,real_inner_smul_left,real_inner_smul_right,hT x y]

/-- Inverse reconstruction corrects any admissible pair for nonzero scale. -/
theorem inverseApproximation_mem (B T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    {p : Phase V} (hp : p ∈ constrainedGraph T.ker B) {t : ℝ} (ht : t ≠ 0) :
    p+t⁻¹ • inverseError B T p ∈ graphSubmodule (kernelPenalty B T t) := by
  let y := p.snd-B p.fst
  let r := (reconstruct T y).val
  have hk : T p.fst = 0 := LinearMap.mem_ker.mp hp.1
  have hy : y ∈ T.range := by
    rw [← hT.adjoint_eq, ← LinearMap.orthogonal_ker]
    exact hp.2
  have hr : T r = y := (reconstruct_image T y).trans (Submodule.starProjection_eq_self_iff.mpr hy)
  apply (mem_graphSubmodule _ _).mpr
  change p.snd+t⁻¹ • B r = B (p.fst+t⁻¹ • r)+t • T (p.fst+t⁻¹ • r)
  rw [map_add,map_smul,map_add,map_smul,hk,hr,zero_add,smul_smul,mul_inv_cancel₀ ht,one_smul]
  dsimp [y]
  abel

/-- A symmetric penalty can have arbitrary nonzero eigenvalues on the
kernel complement. The inverse on its range controls both projections. -/
theorem kernelPenalty_projection_bound (B T : V →ₗ[ℝ] V)
    (hB : B.IsSymmetric) (hT : T.IsSymmetric) (z : Phase V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 →
      ‖(graphSubmodule (kernelPenalty B T t)).starProjection z -
        (constrainedGraph T.ker B).starProjection z‖ ≤ C * ‖t⁻¹‖ := by
  let R := constrainedGraph T.ker B
  let p := R.starProjection z
  let q := z-p
  let a := inverseError B T p
  let b := rotate (inverseError B T (unrotate q))
  refine ⟨‖a+b‖+‖a‖, add_nonneg (norm_nonneg _) (norm_nonneg _), fun t ht => ?_⟩
  exact correction_projection_bound T.ker B _ (fun x y => (hB x y).symm)
    (fun x y => (kernelPenalty_symmetric B T hB hT t x y).symm)
    (inverseError B T) t⁻¹ (fun _ hp => inverseApproximation_mem B T hT hp ht) z

/-- Pointwise graph projection limit for a symmetric kernel constraint. -/
theorem kernelPenalty_projection_limit (B T : V →ₗ[ℝ] V)
    (hB : B.IsSymmetric) (hT : T.IsSymmetric) (z : Phase V) :
    Tendsto (fun t : ℝ => (graphSubmodule (kernelPenalty B T t)).starProjection z) atTop
      (nhds ((constrainedGraph T.ker B).starProjection z)) := by
  obtain ⟨C,_,hC⟩ := kernelPenalty_projection_bound B T hB hT z
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  refine squeeze_zero' (g := fun t : ℝ => C*‖t⁻¹‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hC t ht.ne'
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm.const_mul C

/-- Linear correction using reconstruction on the range. -/
def inverseErrorMap (B T : V →ₗ[ℝ] V) : Phase V →ₗ[ℝ] Phase V :=
  let P := WithLp.linearEquiv 2 ℝ (V × V)
  let D := ((LinearMap.snd ℝ V V) - B.comp (LinearMap.fst ℝ V V)).comp P.toLinearMap
  let R := T.kerᗮ.subtype.comp ((reconstructLinear T).comp D)
  P.symm.toLinearMap.comp (R.prod (B.comp R))

/-- Uniform reciprocal bound with the inverse correction norm. -/
theorem kernelPenalty_operator_bound (B T : V →ₗ[ℝ] V)
    (hB : B.IsSymmetric) (hT : T.IsSymmetric) (t : ℝ) (ht : t ≠ 0) :
    ‖(graphSubmodule (kernelPenalty B T t)).starProjection -
      (constrainedGraph T.ker B).starProjection‖ ≤
      (3 * ‖(inverseErrorMap B T).toContinuousLinearMap‖) * ‖t⁻¹‖ := by
  exact correction_operator_bound T.ker B _ (fun x y => (hB x y).symm)
    (fun x y => (kernelPenalty_symmetric B T hB hT t x y).symm)
    (inverseErrorMap B T).toContinuousLinearMap t⁻¹
    (fun _ hp => inverseApproximation_mem B T hT hp ht)

/-- Graph projections converge in operator norm to the kernel constraint. -/
theorem kernelPenalty_operator_limit (B T : V →ₗ[ℝ] V)
    (hB : B.IsSymmetric) (hT : T.IsSymmetric) :
    Tendsto (fun t : ℝ => (graphSubmodule (kernelPenalty B T t)).starProjection) atTop
      (nhds (constrainedGraph T.ker B).starProjection) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  let C := 3 * ‖(inverseErrorMap B T).toContinuousLinearMap‖
  refine squeeze_zero' (g := fun t : ℝ => C * ‖t⁻¹‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact kernelPenalty_operator_bound B T hB hT t ht.ne'
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).norm.const_mul C


end

end Incidence.Linearized.OperatorRelation
