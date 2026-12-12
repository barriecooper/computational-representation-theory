module

public import CRT.Algebraic.Deformation.PoweredChartMetric
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial WeightedChart

noncomputable section

/-- Evaluation of the actual coordinate residual at the variable chart
point, in the same metric space as the correction map. -/
def evaluatedChartResidual (n : ℕ) (a b : ℂ) (x : ChartCoordinates) : ChartCoordinates :=
  WithLp.toLp 2 (fun i => eval (fun j => x j) (basedChartResidual n a b i))

theorem evaluatedChartResidual_strictDerivative (n : ℕ) (a b : ℂ) :
    HasStrictFDerivAt (evaluatedChartResidual n a b)
      (metricDerivative n a).toContinuousLinearMap (WithLp.toLp 2 ![a,b]) := by
  rw [hasStrictFDerivAt_piLp 2]
  intro i
  let base : ChartCoordinates := WithLp.toLp 2 ![a,b]
  fin_cases i
  · have hf : (fun x : ChartCoordinates => evaluatedChartResidual n a b x 0) =
        fun x => x 0^n-a^n := by
      funext x
      simp [evaluatedChartResidual,basedChartResidual,transverse,aeval_X]
    change HasStrictFDerivAt (fun x : ChartCoordinates => evaluatedChartResidual n a b x 0)
      ((PiLp.proj 2 (fun _ : Fin 2 => ℂ) 0).comp (metricDerivative n a).toContinuousLinearMap) base
    rw [hf]
    have hd := ((PiLp.hasStrictFDerivAt_apply (𝕜 := ℂ) 2 base (0 : Fin 2)).pow n).sub_const (a^n)
    apply hd.congr_fderiv
    ext x
    change ((n : ℕ) • a^(n-1))*x 0 = transverseSlope n a*x 0
    rw [nsmul_eq_mul,transverseSlope]
  · have hf : (fun x : ChartCoordinates => evaluatedChartResidual n a b x 1) =
        fun x => x 1-b := by
      funext x
      simp [evaluatedChartResidual,basedChartResidual,transverse,aeval_X]
    change HasStrictFDerivAt (fun x : ChartCoordinates => evaluatedChartResidual n a b x 1)
      ((PiLp.proj 2 (fun _ : Fin 2 => ℂ) 1).comp (metricDerivative n a).toContinuousLinearMap) base
    rw [hf]
    apply ((PiLp.hasStrictFDerivAt_apply (𝕜 := ℂ) 2 base (1 : Fin 2)).sub_const b).congr_fderiv
    rfl

theorem evaluatedChartResidual_fderiv (n : ℕ) (a b : ℂ) :
    fderiv ℂ (evaluatedChartResidual n a b) (WithLp.toLp 2 ![a,b]) =
      (metricDerivative n a).toContinuousLinearMap :=
  (evaluatedChartResidual_strictDerivative n a b).hasFDerivAt.fderiv

end

end Incidence.ProductWitnessTangent
