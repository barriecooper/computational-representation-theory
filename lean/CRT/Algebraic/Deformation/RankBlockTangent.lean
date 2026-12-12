module

public import CRT.Algebraic.Deformation.RankBlockChart
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace Incidence.Linearized.RankBlock

open Filter

noncomputable section

variable {X N Y Q : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- In a differentiable pivot chart the kernel-to-cokernel derivative
vanishes along locally rank-preserving curves with zero off-diagonal
blocks at the base. The inverse pivot is assumed differentiable. -/
theorem locally_constant_rank_tangent
    (A : ℝ → (X ≃L[ℝ] Y)) (B : ℝ → N →L[ℝ] Y) (C : ℝ → X →L[ℝ] Q)
    (D : ℝ → N →L[ℝ] Q)
    (A' : Y →L[ℝ] X) (B' : N →L[ℝ] Y) (C' : X →L[ℝ] Q) (D' : N →L[ℝ] Q)
    (hA : HasDerivAt (fun t => (A t).symm.toContinuousLinearMap) A' 0)
    (hB : HasDerivAt B B' 0) (hC : HasDerivAt C C' 0) (hD : HasDerivAt D D' 0)
    (hB₀ : B 0 = 0) (hC₀ : C 0 = 0)
    (h : ∀ᶠ t in nhds (0 : ℝ),
      Module.finrank ℝ (assemble (A t).toLinearEquiv.toLinearMap
        (B t).toLinearMap (C t).toLinearMap (D t).toLinearMap).range = Module.finrank ℝ X) :
    D' = 0 := by
  let I := fun t => (A t).symm.toContinuousLinearMap
  have he : (fun t => (C t).comp ((I t).comp (B t))) =ᶠ[nhds 0] D := by
    filter_upwards [h] with t ht
    have h' := (pivot_rank_iff _ _ _ _).mp ht
    apply ContinuousLinearMap.ext
    intro n
    exact (LinearMap.congr_fun h' n).symm
  have hc := hC.clm_comp (hA.clm_comp hB)
  have hz : HasDerivAt (fun t => (C t).comp ((I t).comp (B t))) 0 0 := by
    simpa [I,hB₀,hC₀] using hc
  exact hD.unique (hz.congr_of_eventuallyEq he.symm)

end

end Incidence.Linearized.RankBlock
