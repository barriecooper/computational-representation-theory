module

public import CRT.Algebraic.Deformation.Lifting.Framed
public import CRT.Algebraic.Feedback.RamifiedLift
public import CRT.Algebraic.Geometry.Results.PoweredChartTransition

@[expose] public section

namespace Incidence.QuadraticFeedback

open Linearized

variable {R : Type*} [CommRing R]

/-- Directions are ordered as input displacement and feedback parameter
displacement. The output here is the marked state displacement itself. -/
def stateSystem (a z : R) : System R R R (R × R) R where
  state := stateDifferential a z
  forcing := (LinearMap.id : R →ₗ[R] R).coprod (z ^ 2 • LinearMap.id)
  observe := LinearMap.id
  direct := 0

theorem stateSystem_lift_iff (a z dx da : R) :
    Nonempty ((stateSystem a z).Lift (dx, da)) ↔
      ∃ dz : R, slope a z * dz - dx - z ^ 2 * da = 0 := by
  rw [System.lift_iff]
  exact jet_obstruction_iff a z da dx

/-- In translated state coordinates, scaling the transverse output of
the power chart by -a commutes with the marked state derivative. -/
theorem stateDifferential_power_two {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : a ≠ 0) (s u : K) :
    stateDifferential a (1 / (2 * a) + s) u =
      -a * (ChartObstruction.powerTangent 2 s u (0 : K)).1 := by
  change (1 - 2 * a * (1 / (2 * a) + s)) * u = -a * ((2 : K) * s ^ (2 - 1) * u)
  field_simp
  ring

theorem critical_parameter_control :
    ¬ Nonempty ((stateSystem (1 : ℚ) (1 / 2)).Lift (1, 0)) ∧
      Nonempty ((stateSystem (1 : ℚ) (1 / 2)).Lift (1, -4)) := by
  rw [stateSystem_lift_iff, stateSystem_lift_iff]
  constructor
  · rintro ⟨dz, hd⟩
    norm_num [slope] at hd
  · exact ⟨0, by norm_num [slope]⟩

end Incidence.QuadraticFeedback
