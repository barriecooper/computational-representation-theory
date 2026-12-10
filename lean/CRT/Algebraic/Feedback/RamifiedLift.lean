module

public import CRT.Algebraic.Feedback.Quadratic
public import CRT.Algebraic.Feedback.Singular
public import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Incidence.QuadraticFeedback

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Exact normal form relative to any marked critical solution. This also
applies in polynomial and formal series rings. -/
theorem critical_normal_form {a x₀ z₀ x z : R}
    (mark : residual a x₀ z₀ = 0) (critical : slope a z₀ = 0) :
    residual a x z = 0 ↔ x - x₀ = -a * (z - z₀) ^ 2 := by
  have h := residual_expansion a x₀ z₀ (x - x₀) (z - z₀)
  rw [add_sub_cancel, add_sub_cancel, mark, critical, zero_mul, zero_sub, zero_add] at h
  rw [h]
  constructor <;> intro hl <;> linear_combination -hl

/-- The exact first jet, including variation of the parameter. All
increments have zero constant coefficient. -/
theorem first_jet (a x z : R) (da dx dz : PowerSeries R)
    (ha : constantCoeff da = 0) (hz : constantCoeff dz = 0) :
    coeff 1 (residual (C a + da) (C x + dx) (C z + dz)) =
      slope a z * coeff 1 dz - coeff 1 dx - z ^ 2 * coeff 1 da := by
  simp [residual, slope, pow_two, PowerSeries.coeff_one_mul, ha, hz]
  ring

/-- The two-term state complex has the same carrier in degrees zero and
one and differential given by the marked slope. -/
def stateDifferential (a z : R) : R →ₗ[R] R := slope a z • LinearMap.id

theorem jet_obstruction_iff (a z da dx : R) :
    AffineFeedback.forcingClass (stateDifferential a z) (dx + z ^ 2 * da) = 0 ↔
      ∃ dz : R, slope a z * dz - dx - z ^ 2 * da = 0 := by
  rw [AffineFeedback.forcingClass_eq_zero_iff, AffineFeedback.fibre_nonempty_iff]
  change (∃ dz : R, slope a z * dz = dx + z ^ 2 * da) ↔ _
  constructor <;> rintro ⟨dz, h⟩ <;> exact ⟨dz, by linear_combination h⟩

theorem regular_first_jet {F : Type*} [Field F] (a z da dx : F) (h : slope a z ≠ 0) :
    ∃! dz : F, slope a z * dz - dx - z ^ 2 * da = 0 := by
  refine ⟨(dx + z ^ 2 * da) / slope a z, ?_, ?_⟩
  · field_simp
    ring
  · intro dz hz
    apply (eq_div_iff h).mpr
    linear_combination hz

variable {F : Type*} [Field F] [CharZero F]

theorem critical_series_normal_form (a : F) (ha : a ≠ 0) (dx dz : PowerSeries F) :
    residual (C a) (C (1 / (4 * a)) + dx) (C (1 / (2 * a)) + dz) = 0 ↔
      dx = C (-a) * dz ^ 2 := by
  obtain ⟨hs, hr⟩ := critical_value a ha
  have mark : residual (C a) (C (1 / (4 * a))) (C (1 / (2 * a))) = 0 := by
    simpa only [residual, map_sub, map_mul, map_pow, map_zero] using congrArg C hr
  have crit : slope (C a) (C (1 / (2 * a))) = 0 := by
    simpa only [slope, map_sub, map_mul, map_one, map_ofNat, map_zero] using congrArg C hs
  rw [critical_normal_form mark crit, add_sub_cancel_left, add_sub_cancel_left, map_neg]

theorem no_linear_series_lift (a c : F) (ha : a ≠ 0) (hc : c ≠ 0)
    (dz : PowerSeries F) (marked : constantCoeff dz = 0) :
    residual (C a) (C (1 / (4 * a)) + C c * X) (C (1 / (2 * a)) + dz) ≠ 0 := by
  intro h
  have he := congrArg (coeff 1) ((critical_series_normal_form a ha _ _).mp h)
  apply hc
  simpa [pow_two, PowerSeries.coeff_one_mul, marked] using he

theorem no_linear_polynomial_lift (a c : F) (ha : a ≠ 0) (hc : c ≠ 0)
    (dz : Polynomial F) (marked : dz.coeff 0 = 0) :
    residual (Polynomial.C a) (Polynomial.C (1 / (4 * a)) + Polynomial.C c * Polynomial.X)
      (Polynomial.C (1 / (2 * a)) + dz) ≠ 0 := by
  intro h
  apply no_linear_series_lift a c ha hc (dz : PowerSeries F) (by simpa using marked)
  have mapped := congrArg (Polynomial.coeToPowerSeries.ringHom (R := F)) h
  simpa only [residual, map_sub, map_add, map_mul, map_pow, map_zero,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using mapped

theorem ramified_series_lift (a : F) (ha : a ≠ 0) :
    residual (C a) (C (1 / (4 * a)) + C (-a) * X ^ 2)
      (C (1 / (2 * a)) + X) = 0 :=
  (critical_series_normal_form a ha _ _).mpr rfl

/-- The converse order construction requires a specified square root of
the residual factor. A unit factor can be supplied with its constant term
nonzero, but this construction only uses its exact square identity. -/
theorem lift_of_factor_square (a : F) (ha : a ≠ 0) (k : Nat) (factor root : PowerSeries F)
    (square : root ^ 2 = factor) :
    residual (C a) (C (1 / (4 * a)) + C (-a) * X ^ (k + k) * factor)
      (C (1 / (2 * a)) + X ^ k * root) = 0 := by
  apply (critical_series_normal_form a ha _ _).mpr
  rw [mul_pow, square, pow_add, pow_two]
  ring

theorem critical_order (a : F) (ha : a ≠ 0) {dx dz : PowerSeries F}
    (lift : residual (C a) (C (1 / (4 * a)) + dx) (C (1 / (2 * a)) + dz) = 0) :
    order dx = order dz + order dz := by
  rw [(critical_series_normal_form a ha _ _).mp lift, pow_two, order_mul, order_mul]
  have hc : order (C (-a)) = 0 := by
    apply le_antisymm _ zero_le
    exact order_le 0 (by simpa using neg_ne_zero.mpr ha)
  rw [hc, zero_add]

theorem no_cubic_series_lift (a : F) (ha : a ≠ 0) (dz : PowerSeries F) :
    residual (C a) (C (1 / (4 * a)) + X ^ 3) (C (1 / (2 * a)) + dz) ≠ 0 := by
  intro h
  have he := critical_order a ha h
  rw [order_X_pow] at he
  cases ho : order dz with
  | top => simp [ho] at he
  | coe k =>
    rw [ho, ← ENat.natCast_add] at he
    have hk := ENat.natCast_inj.mp he
    omega

end Incidence.QuadraticFeedback
