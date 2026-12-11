module

public import CRT.Algebraic.Deformation.Lifting.Framed
public import CRT.Algebraic.Geometry.Results.StableLaurent

@[expose] public section

namespace Incidence.StableRepresentation

open Linearized

noncomputable section

/-- Both the state equation and the readout use the chosen scaled
representation. The forcing parameter remains the original input. -/
def scalarSystem (a : ℝ) : System ℝ ℝ ℝ ℝ ℝ :=
  ⟨scalarFrame a, LinearMap.id, scalarFrame a, 0⟩

/-- The original representation is retained for well-scaled coefficients.
The identity chart is used elsewhere, including at zero. -/
def chartScale (a : ℝ) : ℝ := if 1 / 2 ≤ ‖a‖ then a else 1

theorem chartScale_norm (a : ℝ) : (1 / 2 : ℝ) ≤ ‖chartScale a‖ := by
  unfold chartScale
  split
  · assumption
  · norm_num

theorem chartScale_nonzero (a : ℝ) : chartScale a ≠ 0 := by
  have h := chartScale_norm a
  intro he
  rw [he, norm_zero] at h
  norm_num at h

def chartLift (a p : ℝ) : (scalarSystem (chartScale a)).Lift p :=
  ⟨(chartScale a)⁻¹ * p, by
    change chartScale a * ((chartScale a)⁻¹ * p) = p
    rw [← mul_assoc, mul_inv_cancel₀ (chartScale_nonzero a), one_mul]⟩

theorem chart_readout (a p : ℝ) :
    (scalarSystem (chartScale a)).observe (chartLift a p).val +
      (scalarSystem (chartScale a)).direct p = p := by
  have h := (chartLift a p).property
  change chartScale a * ((chartScale a)⁻¹ * p) = p at h
  change chartScale a * ((chartScale a)⁻¹ * p) + 0 = p
  rw [add_zero, h]

theorem chart_residual_to_state (a p x : ℝ) :
    ‖x - (chartLift a p).val‖ ≤ 2 * ‖(scalarSystem (chartScale a)).state x - p‖ := by
  have hb := chartScale_norm a
  have hpos : 0 < ‖chartScale a‖ := lt_of_lt_of_le (by norm_num) hb
  have hi : ‖chartScale a‖⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  have hh : scalarFrame (chartScale a) (chartLift a p).val = p :=
    (chartLift a p).property
  rw [scalarFrame_error _ _ _ (chartScale_nonzero a), hh]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end

end Incidence.StableRepresentation
