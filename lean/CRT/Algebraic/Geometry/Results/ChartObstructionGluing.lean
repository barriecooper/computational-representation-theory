module

public import CRT.Algebraic.Geometry.Results.PoweredChartTransition
public import CRT.Algebraic.Geometry.Results.ChartObstructionCech

@[expose] public section

namespace Incidence.ChartObstruction

open MvPolynomial MELMultivariateFiltration ProductWitnessTangent

noncomputable section

/-- The overlap is polynomial in the transverse coordinate and Laurent in
the direction coordinate. -/
abbrev Laurent := AddMonoidAlgebra ℂ ℤ
abbrev Overlap := Polynomial Laurent

/-- The Laurent monomial of the supplied exponent. -/
def directionPower (i : ℤ) : Laurent := AddMonoidAlgebra.single i 1

@[simp] theorem directionPower_zero : directionPower 0 = 1 := rfl

theorem directionPower_mul (i j : ℤ) :
    directionPower i * directionPower j = directionPower (i + j) := by
  simp [directionPower, AddMonoidAlgebra.single_mul_single]

@[simp] theorem directionPower_pow (i : ℤ) (n : ℕ) :
    directionPower i ^ n = directionPower ((n : ℤ) * i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, directionPower_mul, Nat.cast_succ, add_mul, one_mul]

/-- The unit b and its inverse in the actual overlap ring. -/
theorem direction_inverse :
    (Polynomial.C (directionPower 1) : Overlap) * Polynomial.C (directionPower (-1)) = 1 := by
  rw [← map_mul, directionPower_mul]
  simp

/-- Reciprocal substitution on the coefficient ring. -/
def invertDirection : Laurent ≃ₐ[ℂ] Laurent :=
  AddMonoidAlgebra.domCongr ℂ ℂ (AddEquiv.neg ℤ)

@[simp] theorem invertDirection_coeff (p : Laurent) (i : ℤ) :
    (invertDirection p).coeff i = p.coeff (-i) :=
  Finsupp.mapDomain_equiv_apply p.coeff i

@[simp] theorem invertDirection_power (i : ℤ) :
    invertDirection (directionPower i) = directionPower (-i) :=
  AddMonoidAlgebra.domCongr_single ..

@[simp] theorem invertDirection_invertDirection (p : Laurent) :
    invertDirection (invertDirection p) = p := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp

/-- Include a regular chart direction polynomial in its Laurent coefficient ring. -/
def includeDirection : Polynomial ℂ →ₐ[ℂ] Laurent :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (Nat.castAddMonoidHom ℤ)

theorem includeDirection_coeff (p : Polynomial ℂ) :
    (includeDirection p).coeff = firstRow p := rfl

/-- Express a chart polynomial in the overlap before changing frames. -/
def chartPolynomial : Polynomials 2 →+* Overlap :=
  (Polynomial.mapRingHom
    (includeDirection.toRingHom.comp (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingHom)).comp
    (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.toRingHom

theorem chartPolynomial_coeff (f : Polynomials 2) (j : ℕ) :
    (chartPolynomial f).coeff j =
      includeDirection (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (WeightedChart.transverseCoefficient j f)) :=
  Polynomial.coeff_map _ _

/-- Pull back along the weight-one source coordinate change c = ab, d = b⁻¹. -/
def pullSecond : Overlap →+* Overlap :=
  Polynomial.eval₂RingHom (Polynomial.C.comp invertDirection.toRingHom)
    (Polynomial.C (directionPower 1) * Polynomial.X)

theorem pullSecond_coeff (f : Overlap) (j : ℕ) :
    (pullSecond f).coeff j = directionPower j * invertDirection (f.coeff j) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp [hf, hg, mul_add]
  | monomial k p =>
    change (Polynomial.eval₂ (Polynomial.C.comp invertDirection.toRingHom)
        (Polynomial.C (directionPower 1) * Polynomial.X) (Polynomial.monomial k p)).coeff j = _
    rw [Polynomial.eval₂_monomial, mul_pow]
    change (Polynomial.C (invertDirection p) * (Polynomial.C (directionPower 1) ^ k *
      Polynomial.X ^ k)).coeff j = _
    rw [← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, directionPower_pow, mul_one]
    by_cases h : j = k
    · subst j
      simp [Polynomial.coeff_X_pow, mul_comm]
    · simp [Polynomial.coeff_X_pow, h]


/-- The overlap substitution goes back to the original chart under the same
coordinate change with the direction variables interchanged. -/
theorem pullSecond_involutive : Function.Involutive pullSecond := by
  intro f
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [pullSecond_coeff, pullSecond_coeff, map_mul, invertDirection_power,
    invertDirection_invertDirection, ← mul_assoc, directionPower_mul, add_neg_cancel,
    directionPower_zero, one_mul]

/-- The transverse output of the weight-n target differential, evaluated at
the powered image of the first source chart. -/
def targetTransverse (n : ℕ) (g h : Overlap) : Overlap :=
  (transitionTangent n ((Polynomial.X : Overlap) ^ n)
    (Polynomial.C (directionPower 1)) (Polynomial.C (directionPower (-1))) g h).1

/-- The mixed term contains a^n, so it contributes nothing at transverse indices
below n-1. -/
theorem targetTransverse_coeff (n : ℕ) (j : Fin (n - 1)) (g h : Overlap) :
    (targetTransverse n g h).coeff j.val = directionPower n * g.coeff j.val := by
  have hj : j.val < n := by have := j.isLt; omega
  simp only [targetTransverse, transitionTangent, Polynomial.coeff_add, ← map_pow,
    directionPower_pow, mul_one, Polynomial.coeff_C_mul]
  have hm : (n : Overlap) * Polynomial.X ^ n * Polynomial.C (directionPower (n - 1 : ℕ)) * h =
      Polynomial.X ^ n * ((n : Overlap) * Polynomial.C (directionPower (n - 1 : ℕ)) * h) := by ring
  rw [hm, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hj), add_zero]

/-- A transverse row equation from the actual overlap transition is exactly
the reflected and shifted Laurent coefficient equation. -/
theorem row_transition_iff {n j : ℕ} (hj : j ≤ n) (p q : Laurent) :
    directionPower j * invertDirection q = directionPower n * p ↔
      p.coeff = transport (n - j) q.coeff := by
  have hcast : ((n - j : ℕ) : ℤ) = (n : ℤ) - j := Int.ofNat_sub hj
  constructor
  · intro h
    ext i
    have he := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) (i + n)
    rw [mul_comm (directionPower j), mul_comm (directionPower n)] at he
    simp only [directionPower, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
      invertDirection_coeff] at he
    rw [transport_apply, hcast]
    convert he.symm using 2 <;> omega
  · intro h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [mul_comm (directionPower j), mul_comm (directionPower n)]
    simp only [directionPower, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, invertDirection_coeff]
    rw [h, transport_apply, hcast]
    congr 1
    omega

/-- Invertible transport of localized truncated jets. Each row uses the
weight determined by the transverse order. -/
def overlapTransport (n : ℕ) :
    (Fin (n - 1) → LaurentRow) ≃ₗ[ℂ] (Fin (n - 1) → LaurentRow) :=
  LinearEquiv.piCongrRight fun j => transport (n - j.val)

/-- Equality modulo the discarded transverse powers of the actual tangent
outputs is equivalent to transport of their localized obstruction rows. -/
theorem overlap_transition_iff (n : ℕ) (g g' h : Overlap) :
    (∀ j : Fin (n - 1), (pullSecond g').coeff j.val = (targetTransverse n g h).coeff j.val) ↔
      (fun j : Fin (n - 1) => (g.coeff j.val).coeff) =
        overlapTransport n (fun j => (g'.coeff j.val).coeff) := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [pullSecond_coeff, targetTransverse_coeff]
  exact row_transition_iff (by have := j.isLt; omega) _ _

/-- For actual regular chart representatives the overlap relation is exactly
the kernel equation of the two-chart Čech differential. -/
theorem polynomial_obstruction_compatibility_iff (n : ℕ) (g g' : Polynomials 2) (h : Overlap) :
    (∀ j : Fin (n - 1), (pullSecond (chartPolynomial g')).coeff j.val =
      (targetTransverse n (chartPolynomial g) h).coeff j.val) ↔
    cechDifference n (fun j =>
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (WeightedChart.transverseCoefficient j.val g),
       MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (WeightedChart.transverseCoefficient j.val g'))) = 0 := by
  rw [overlap_transition_iff]
  simp only [chartPolynomial_coeff, includeDirection_coeff]
  constructor
  · intro hh
    funext j
    change firstRow _ - transport (n - j.val) (firstRow _) = 0
    exact sub_eq_zero.mpr (congrFun hh j)
  · intro hh
    funext j
    exact sub_eq_zero.mp (congrFun hh j)

/-- The representative equation depends only on the two local quotient
classes, expressed through the earlier transverse obstruction equivalence. -/
theorem localClass_compatibility_iff {n : ℕ} (hn : 0 < n) (g g' : Polynomials 2) (h : Overlap) :
    (∀ j : Fin (n - 1), (pullSecond (chartPolynomial g')).coeff j.val =
      (targetTransverse n (chartPolynomial g) h).coeff j.val) ↔
    cechDifference n (fun j =>
      (localRows hn (Submodule.Quotient.mk g) j, localRows hn (Submodule.Quotient.mk g') j)) = 0 := by
  simpa only [localRows_mk] using polynomial_obstruction_compatibility_iff n g g' h

/-- A compatible pair has polynomial transverse input lifts on each chart. -/
theorem compatible_transverse_lifts {n : ℕ} (hn : 0 < n) (g g' : Polynomials 2) (h : Overlap)
    (hc : ∀ j : Fin (n - 1), (pullSecond (chartPolynomial g')).coeff j.val =
      (targetTransverse n (chartPolynomial g) h).coeff j.val) :
    (∃ v : Fin 2 → Polynomials 2, inputJacobian X (WeightedChart.transverse n (X 0)) v = g) ∧
    (∃ v : Fin 2 → Polynomials 2, inputJacobian X (WeightedChart.transverse n (X 0)) v = g') := by
  have hz := (localClass_compatibility_iff hn g g' h).mp hc
  have hrows := cechDifference_injective n (hz.trans ((cechDifference n).map_zero).symm)
  rw [transverse_liftable_iff hn, transverse_liftable_iff hn]
  constructor
  · intro j hj
    apply (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective
    simpa using congrArg Prod.fst (congrFun hrows ⟨j, hj⟩)
  · intro j hj
    apply (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective
    simpa using congrArg Prod.snd (congrFun hrows ⟨j, hj⟩)


end

end Incidence.ChartObstruction
