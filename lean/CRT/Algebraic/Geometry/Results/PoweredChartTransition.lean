module

public import CRT.Algebraic.Deformation.Ramification

@[expose] public section

namespace Incidence.ChartObstruction

open MvPolynomial TrivSqZeroExt
open MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent

section Ring

variable {R : Type*} [CommRing R]

/-- Overlap transition of weight n, with the inverse direction supplied. -/
def transition (n : ℕ) (a b inverse : R) : R × R :=
  (a * b ^ n, inverse)

theorem transition_inverse (n : ℕ) {b inverse : R} (h : b * inverse = 1) (a : R) :
    transition n (transition n a b inverse).1 inverse b = (a, b) := by
  simp [transition, mul_assoc, ← mul_pow, h]

theorem transition_power (n : ℕ) (a b inverse : R) :
    transition n (a ^ n) b inverse = ((transition 1 a b inverse).1 ^ n,
      (transition 1 a b inverse).2) := by
  simp [transition, mul_pow]

/-- Differential of the weighted transition on the overlap. -/
def transitionTangent (n : ℕ) (a b inverse u v : R) : R × R :=
  (b ^ n * u + (n : R) * a * b ^ (n - 1) * v, -(inverse ^ 2 * v))

/-- Differential of the powered chart map. -/
def powerTangent (n : ℕ) (a u v : R) : R × R :=
  ((n : R) * a ^ (n - 1) * u, v)

theorem transition_tangent_square {n : ℕ} (hn : 0 < n) (a b inverse u v : R) :
    powerTangent n (transition 1 a b inverse).1
      (transitionTangent 1 a b inverse u v).1 (transitionTangent 1 a b inverse u v).2 =
    transitionTangent n (a ^ n) b inverse (powerTangent n a u v).1
      (powerTangent n a u v).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply Prod.ext
  · simp only [transition, transitionTangent, powerTangent, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one, mul_pow, pow_succ]
    ring
  · rfl

/-- The overlap inverse direction and its derivative are inverse in the
dual-number ring, so the second component differentiates reciprocal substitution. -/
theorem reciprocal_jet {b inverse : R} (h : b * inverse = 1) (v : R) :
    let z : DualNumber R := ⟨b, v⟩
    let t : DualNumber R := ⟨inverse, -(inverse ^ 2 * v)⟩
    z * t = 1 := by
  intro z t
  exact TrivSqZeroExt.ext h (calc
    (z * t).snd = z.fst * t.snd + z.snd * t.fst := DualNumber.snd_mul z t
    _ = (1 - b * inverse) * (v * inverse) := by dsimp [z, t]; ring
    _ = (1 : DualNumber R).snd := by rw [h, sub_self, zero_mul]; rfl)

end Ring

theorem transition_agrees_with_charts (n : ℕ) {a b : ℂ} (hb : b ≠ 0) :
    WeightedChart.firstChart n a b =
      WeightedChart.secondChart n (transition n a b b⁻¹).1 (transition n a b b⁻¹).2 :=
  (WeightedChart.chart_transition n).mpr ⟨hb, rfl, rfl⟩

theorem transition_agrees_with_plane {a b : ℂ} (hb : b ≠ 0) :
    PlaneBlowup.chartX a b =
      PlaneBlowup.chartY (transition 1 a b b⁻¹).2 (transition 1 a b b⁻¹).1 :=
  (PlaneBlowup.chart_transition).mpr ⟨hb, rfl, by simp [transition]⟩

/-- The polynomial component of the weighted transition has the stated
Jacobian at arbitrary supplied polynomial coordinates. -/
theorem transition_inputJacobian (n : ℕ) (x v : Fin 2 → Polynomials 2) :
    inputJacobian x (X 0 * X 1 ^ n) v =
      (transitionTangent n (x 0) (x 1) 0 (v 0) (v 1)).1 := by
  change (∑ i : Fin 2, aeval x (pderiv i (X 0 * X 1 ^ n)) * v i) = _
  rw [Fin.sum_univ_two]
  simp [transitionTangent, pderiv_X, mul_comm, mul_left_comm]
  ring

/-- The power Jacobian is the earlier transverse input Jacobian at
the universal coordinates. -/
theorem power_inputJacobian (n : ℕ) (v : Fin 2 → Polynomials 2) :
    (inputJacobian X (WeightedChart.transverse n (X 0)) v,
      inputJacobian X (WeightedChart.transverse n (X 1)) v) =
    powerTangent n (X 0) (v 0) (v 1) := by
  exact Prod.ext (transverse_inputJacobian n v).1 (transverse_inputJacobian n v).2

end Incidence.ChartObstruction
