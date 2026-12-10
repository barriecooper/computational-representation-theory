module

public import CRT.Algebraic.Deformation.Lifting.Descent
public import CRT.Algebraic.Geometry.Results.ChartObstructionGluing

@[expose] public section

namespace Incidence.ChartObstruction

open MELMultivariateFiltration MvPolynomial

/-- The full chart derivative on the overlap has no state kernel when
the transverse coordinate is nonzero in the coefficient domain. -/
theorem powerTangent_injective_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : Nat} (hn : (n : R) ≠ 0) {a : R} (ha : a ≠ 0) :
    Function.Injective (fun u : R × R => powerTangent n a u.1 u.2) := by
  intro u v h
  apply Prod.ext
  · have h₁ := congrArg Prod.fst h
    change (n : R) * a ^ (n - 1) * u.1 = (n : R) * a ^ (n - 1) * v.1 at h₁
    exact mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero _ ha)) h₁
  · have hs := congrArg Prod.snd h
    exact hs

/-- Compatible full targets lift compatibly in the Laurent overlap.
The right data in this comparison have already been pulled back as ring
elements. The tangent transition still acts on both their components. -/
theorem actual_lifts_match_on_overlap {n : Nat} (hn : 0 < n)
    (u v g h : Overlap × Overlap)
    (left : powerTangent n Polynomial.X u.1 u.2 = g)
    (right : powerTangent n
      (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
         (Polynomial.C (directionPower (-1)))).1 v.1 v.2 = h)
    (compatible : transitionTangent n ((Polynomial.X : Overlap) ^ n)
      (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1))) g.1 g.2 = h) :
    transitionTangent 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1))) u.1 u.2 = v := by
  have hb : (Polynomial.C (directionPower 1) : Overlap) ≠ 0 := by
    intro h
    have he := direction_inverse
    rw [h, zero_mul] at he
    exact zero_ne_one he
  have ha : (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
       (Polynomial.C (directionPower (-1)))).1 ≠ 0 := by
    simpa [transition] using mul_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Overlap) ≠ 0) hb
  have hn' : (n : Overlap) ≠ 0 := by
    intro h
    have h₁ := congrArg (fun p : Overlap => (p.coeff 0).coeff 0) h
    have hz : (n : ℂ) = 0 := by
      change ((n : Overlap).coeff 0).coeff 0 = 0 at h₁
      rw [← map_natCast Polynomial.C, Polynomial.coeff_C_zero] at h₁
      simpa using h₁
    exact (Nat.cast_ne_zero.mpr hn.ne') hz
  apply powerTangent_injective_of_ne_zero hn' ha
  dsimp only
  rw [transition_tangent_square hn, right]
  change transitionTangent n ((Polynomial.X : Overlap) ^ n)
    (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1)))
    (powerTangent n Polynomial.X u.1 u.2).1 (powerTangent n Polynomial.X u.1 u.2).2 = h
  rw [left, compatible]

theorem chartPolynomial_X_zero : chartPolynomial (X 0) = Polynomial.X := by
  simp [chartPolynomial, finSuccEquiv_X_zero]

theorem pullSecond_X : pullSecond (Polynomial.X : Overlap) =
    (transition 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1)))).1 := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  rw [Polynomial.eval₂_X]
  simp only [transition, pow_one]
  exact mul_comm _ _

def mapPair {A B : Type*} (f : A → B) (p : A × A) : B × B := (f p.1, f p.2)

theorem powerTangent_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : Nat) (a : A) (u : A × A) :
    mapPair f (powerTangent n a u.1 u.2) = powerTangent n (f a) (f u.1) (f u.2) := by
  simp [mapPair, powerTangent]

/-- Apply the full overlap calculation to the actual regular chart data.
Only full target compatibility is imposed here. Agreement solely of the
truncated obstruction rows does not supply that hypothesis. -/
theorem regular_chart_lifts_match {n : Nat} (hn : 0 < n)
    (u v g h : Polynomials 2 × Polynomials 2)
    (left : powerTangent n (X 0) u.1 u.2 = g)
    (right : powerTangent n (X 0) v.1 v.2 = h)
    (compatible : transitionTangent n ((Polynomial.X : Overlap) ^ n)
      (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1)))
      (chartPolynomial g.1) (chartPolynomial g.2) = mapPair (pullSecond.comp chartPolynomial) h) :
    transitionTangent 1 (Polynomial.X : Overlap) (Polynomial.C (directionPower 1))
      (Polynomial.C (directionPower (-1))) (chartPolynomial u.1) (chartPolynomial u.2) =
        mapPair (pullSecond.comp chartPolynomial) v := by
  apply actual_lifts_match_on_overlap hn (mapPair chartPolynomial u)
    (mapPair (pullSecond.comp chartPolynomial) v) (mapPair chartPolynomial g)
    (mapPair (pullSecond.comp chartPolynomial) h) _ _ compatible
  · have hl := congrArg (mapPair chartPolynomial) left
    rw [powerTangent_map, chartPolynomial_X_zero] at hl
    exact hl
  · have hr := congrArg (mapPair (pullSecond.comp chartPolynomial)) right
    rw [powerTangent_map, RingHom.comp_apply, chartPolynomial_X_zero, pullSecond_X] at hr
    exact hr

/-- The numerical exceptional fibre does have a transverse state kernel. -/
theorem exceptional_kernel {n : Nat} (hn : 1 < n) (u : ℂ) :
    powerTangent n (0 : ℂ) u 0 = (0, 0) := by
  simp [powerTangent, zero_pow (by omega : n - 1 ≠ 0)]

end Incidence.ChartObstruction
