module

public import CRT.Algebraic.Deformation.PoweredChartMetric
public import CRT.Algebraic.Geometry.Results.PoweredChartTransition

@[expose] public section

namespace Incidence.ProductWitnessTangent

open ChartObstruction Linearized

noncomputable section

/-- Orthogonal coordinates for the existing tangent transition. The map
acts on the state perturbation in weight one and on the forcing in weight n. -/
def metricTransition (n : ℕ) (a b : ℂ) : ChartCoordinates →ₗ[ℂ] ChartCoordinates where
  toFun x := let r := transitionTangent n a b b⁻¹ (x 0) (x 1)
    WithLp.toLp 2 ![r.1,r.2]
  map_add' x y := by ext i; fin_cases i <;> simp [transitionTangent,mul_add] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [transitionTangent] <;> ring

theorem metricTransition_square {n : ℕ} (hn : 0 < n) (a b : ℂ) (v : ChartCoordinates) :
    metricDerivative n (a*b) (metricTransition 1 a b v) =
      metricTransition n (a^n) b (metricDerivative n a v) := by
  have h := transition_tangent_square hn a b b⁻¹ (v 0) (v 1)
  have h' := congrArg (fun r : ℂ × ℂ => (WithLp.toLp 2 ![r.1,r.2] : ChartCoordinates)) h
  simpa [metricDerivative,metricTransition,transverseSlope,transition,powerTangent] using h'

theorem metricTransition_injective (n : ℕ) (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    Function.Injective (metricTransition n a b) := by
  intro v w h
  have h₁ := congrArg (fun x : ChartCoordinates => x 1) h
  change -(b⁻¹^2*v 1) = -(b⁻¹^2*w 1) at h₁
  have h₁' := mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hb)) (neg_injective h₁)
  have h₀ := congrArg (fun x : ChartCoordinates => x 0) h
  change b^n*v 0 + (n:ℂ)*a*b^(n-1)*v 1 =
    b^n*w 0 + (n:ℂ)*a*b^(n-1)*w 1 at h₀
  rw [h₁',add_left_inj] at h₀
  have h₀' := mul_left_cancel₀ (pow_ne_zero n hb) h₀
  ext i
  fin_cases i
  · exact h₀'
  · exact h₁'

theorem chart_reconstruct_transport {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (y : ChartCoordinates) :
    metricTransition 1 a b (reconstruct (metricDerivative n a) y).val =
      (reconstruct (metricDerivative n (a*b)) (metricTransition n (a^n) b y)).val := by
  let y' := metricTransition n (a^n) b y
  have hab := mul_ne_zero ha hb
  obtain ⟨v,_,hv⟩ := metricDerivative_generic_inverse hn hab y'
  have h₁ : metricDerivative n (a*b) (metricTransition 1 a b (reconstruct (metricDerivative n a) y).val) = y' := by
    rw [metricTransition_square hn, reconstruct_exact_chart hn ha]
  exact (hv _ h₁).trans (hv _ (reconstruct_exact_chart hn hab y')).symm

theorem chart_reconstruct_transport_bound {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (y : ChartCoordinates) :
    ‖reconstruct (metricDerivative n (a*b)) (metricTransition n (a^n) b y)‖ ≤
      ‖(metricTransition 1 a b).toContinuousLinearMap‖ * ‖reconstruct (metricDerivative n a) y‖ := by
  change ‖(reconstruct (metricDerivative n (a*b)) (metricTransition n (a^n) b y)).val‖ ≤ _
  rw [← chart_reconstruct_transport hn ha hb]
  exact (metricTransition 1 a b).toContinuousLinearMap.le_opNorm _

end

end Incidence.ProductWitnessTangent
