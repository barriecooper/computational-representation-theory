module

public import CRT.Algebraic.Deformation.InputJet
public import CRT.Algebraic.Deformation.ReadoutDirections
public import Mathlib.LinearAlgebra.Isomorphisms
public import CRT.Algebraic.Geometry.WeightedChartLiftCost
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open WeightedChart

theorem transverse_substitution_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (transverse n) := by
  intro f g h
  apply (finSuccEquiv ℂ 1).injective
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  exact (coefficient_transverse hn f j).symm.trans
    ((congrArg (transverseCoefficient (n * j)) h).trans (coefficient_transverse hn g j))

/-- The chart substitution is supplied by the same repeated-squaring
block used in the earlier weighted-chart tariff. -/
theorem power_chart_supplied_exact (m : ℕ) :
    (∃ Q : TupleProgram 2 m (Fin 2), Q.output = fun i => transverse (2 ^ m) (X i)) ∧
      ∀ k (Q : TupleProgram 2 k (Fin 2)),
        Q.output = (fun i => transverse (2 ^ m) (X i)) → m ≤ k := by
  constructor
  · obtain ⟨p, hp⟩ := repeated_square_coordinate m
    apply tuple_of_mem_span p
    intro i
    fin_cases i
    · simpa [transverse, aeval_X] using hp
    · simpa [transverse, aeval_X] using p.input_mem (1 : Fin 2)
  · intro k Q h
    have hd := Q.program.output_degree_le (Q.readout 0)
    change (Q.output 0).totalDegree ≤ 2 ^ k at hd
    rw [congrFun h (0 : Fin 2)] at hd
    change ((transverse (2 ^ m)) (X (0 : Fin 2))).totalDegree ≤ 2 ^ k at hd
    rw [show transverse (2 ^ m) (X (0 : Fin 2)) = (X 0 : Polynomials 2) ^ (2 ^ m) by
      simp [transverse, aeval_X], totalDegree_X_pow] at hd
    exact (pow_le_pow_iff_right₀ (show (1 : ℕ) < 2 by decide)).mp hd

theorem transverse_inputJacobian (n : ℕ) (v : Fin 2 → Polynomials 2) :
    inputJacobian X (transverse n (X (0 : Fin 2))) v =
      (n : Polynomials 2) * X 0 ^ (n - 1) * v 0 ∧
    inputJacobian X (transverse n (X (1 : Fin 2))) v = v 1 := by
  have h₀ : transverse n (X (0 : Fin 2)) = (X 0 : Polynomials 2) ^ n := by
    simp [transverse, aeval_X]
  have h₁ : transverse n (X (1 : Fin 2)) = (X 1 : Polynomials 2) := by
    simp [transverse, aeval_X]
  constructor
  · rw [h₀]
    change (∑ i : Fin 2, aeval X (pderiv i ((X 0 : Polynomials 2) ^ n)) * v i) = _
    rw [Fin.sum_univ_two]
    simp [aeval_X_left_apply, pderiv_X]
  · rw [h₁]
    change (∑ i : Fin 2, aeval X (pderiv i (X (1 : Fin 2) : Polynomials 2)) * v i) = _
    rw [Fin.sum_univ_two]
    simp [aeval_X_left_apply, pderiv_X]

/-- At the exceptional axis the transverse derivative vanishes, and the
direction-coordinate derivative survives. -/
theorem transverse_inputJacobian_exceptional {n : ℕ} (hn : 1 < n)
    (b : ℂ) (v : Fin 2 → Polynomials 2) :
    eval ![0, b] (inputJacobian X (transverse n (X (0 : Fin 2))) v) = 0 ∧
    eval ![0, b] (inputJacobian X (transverse n (X (1 : Fin 2))) v) = eval ![0, b] (v 1) := by
  have h := transverse_inputJacobian n v
  constructor
  · rw [h.1, map_mul, map_mul, map_pow, eval_X]
    simp [show n - 1 ≠ 0 by omega]
  · rw [h.2]

/-- The geometric transverse output lift exists exactly when the first
n-1 transverse coefficients vanish. The second coordinate is free. -/
theorem transverse_liftable_iff {n : ℕ} (hn : 0 < n) (g : Polynomials 2) :
    (∃ v : Fin 2 → Polynomials 2,
      inputJacobian X (transverse n (X (0 : Fin 2))) v = g) ↔
      ∀ j < n - 1, transverseCoefficient j g = 0 := by
  have hdiv : ((X 0 : Polynomials 2) ^ (n - 1)) ∣ g ↔
      ∀ j < n - 1, transverseCoefficient j g = 0 := by
    rw [← map_dvd_iff (finSuccEquiv ℂ 1).toRingEquiv, map_pow]
    change ((finSuccEquiv ℂ 1) (X (0 : Fin 2))) ^ (n - 1) ∣ (finSuccEquiv ℂ 1) g ↔ _
    rw [finSuccEquiv_X_zero, Polynomial.X_pow_dvd_iff]
    rfl
  rw [← hdiv]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(n : Polynomials 2) * v 0, ?_⟩
    rw [← hv, (transverse_inputJacobian n v).1]
    ring
  · rintro ⟨w, rfl⟩
    let v : Fin 2 → Polynomials 2 := ![C ((n : ℂ)⁻¹) * w, 0]
    refine ⟨v, ?_⟩
    rw [(transverse_inputJacobian n v).1]
    change (n : Polynomials 2) * X 0 ^ (n - 1) * (C ((n : ℂ)⁻¹) * w) = _
    have hc : (n : Polynomials 2) * C ((n : ℂ)⁻¹) = 1 := by
      rw [← map_natCast C n, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), map_one]
    calc
      _ = ((n : Polynomials 2) * C ((n : ℂ)⁻¹)) * (X 0 ^ (n - 1) * w) := by ring
      _ = _ := by rw [hc, one_mul]

noncomputable def transverseJet (k : ℕ) :
    Polynomials 2 →ₗ[ℂ] (Fin k → Polynomials 1) :=
  LinearMap.pi fun i => transverseCoefficient i.val

theorem transverseJet_surjective (k : ℕ) : Function.Surjective (transverseJet k) := by
  intro w
  refine ⟨(finSuccEquiv ℂ 1).symm (∑ i : Fin k, Polynomial.monomial i.val (w i)), ?_⟩
  funext i
  change ((finSuccEquiv ℂ 1) ((finSuccEquiv ℂ 1).symm
    (∑ j : Fin k, Polynomial.monomial j.val (w j)))).coeff i.val = w i
  rw [AlgEquiv.apply_symm_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hj
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (fun he => hj (Fin.ext he.symm))]
  · simp

theorem transverse_lift_range {n : ℕ} (hn : 0 < n) :
    LinearMap.range (inputJacobian X (transverse n (X (0 : Fin 2)))) =
      LinearMap.ker (transverseJet (n - 1)) := by
  ext g
  rw [LinearMap.mem_range, transverse_liftable_iff hn, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact h i.val i.isLt
  · intro h j hj
    exact congrFun h ⟨j, hj⟩

/-- The obstruction module is the truncated transverse jet, with
polynomial coefficients in the chart direction. -/
noncomputable def transverseObstructionEquiv {n : ℕ} (hn : 0 < n) :
    (Polynomials 2 ⧸ LinearMap.range (inputJacobian X (transverse n (X (0 : Fin 2))))) ≃ₗ[ℂ]
      (Fin (n - 1) → Polynomials 1) :=
  (Submodule.quotEquivOfEq _ _ (transverse_lift_range hn)).trans
    ((transverseJet (n - 1)).quotKerEquivOfSurjective (transverseJet_surjective _))

/-- A constant change has a coefficient lift on the actual readouts,
although it is outside the geometric transverse derivative at ramification. -/
theorem chart_constant_witness_vs_input {k n : ℕ} (hn : 1 < n)
    (Q : TupleProgram 2 k (Fin 2)) (hQ : Q.output = fun i => transverse n (X i)) :
    (∃ d : Direction 2 k (Fin 2), J Q d 0 = 1) ∧
      (∀ v : Fin 2 → Polynomials 2, inputJacobian X (Q.output 0) v ≠ 1) := by
  constructor
  · refine ⟨(0, fun _ => AffineForm.select (constantSlot 2 k)), ?_⟩
    rw [J_readout_only]
    simp [AffineForm.eval_select, constantSlot, basis]
  · intro v h
    rw [congrFun hQ (0 : Fin 2)] at h
    have hz := (transverse_inputJacobian_exceptional hn 0 v).1
    rw [h, map_one] at hz
    exact one_ne_zero hz

end Incidence.ProductWitnessTangent
