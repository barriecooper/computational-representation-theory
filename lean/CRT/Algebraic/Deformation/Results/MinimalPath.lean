module

public import CRT.Algebraic.Deformation.Results.Minimal
public import CRT.Algebraic.Deformation.ParameterFamilies

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

private theorem lastCases_two_one {m : Fin 2 → Sort*} (a : m (Fin.last 1))
    (b : (i : Fin 1) → m i.castSucc) :
    Fin.lastCases (motive := m) a b (1 : Fin 2) = a := Fin.lastCases_last

private theorem lastCases_two_zero {m : Fin 2 → Sort*} (a : m (Fin.last 1))
    (b : (i : Fin 1) → m i.castSucc) :
    Fin.lastCases (motive := m) a b (0 : Fin 2) = b 0 := Fin.lastCases_castSucc 0

private theorem lastCases_one_zero {m : Fin 1 → Sort*} (a : m (Fin.last 0))
    (b : (i : Fin 0) → m i.castSucc) :
    Fin.lastCases (motive := m) a b (0 : Fin 1) = a := Fin.lastCases_last

private noncomputable def path (l h k : Polynomial ℂ) : PolynomialFamily 2 2 (Fin 2) where
  stages := fun j => Fin.lastCases
    ( (![0, 1, 0, 0], ![0, 0, 1, 0]) )
    (fun i => Fin.lastCases (![0, 1, l], ![0, 1, h]) (fun z => z.elim0) i) j
  readout := ![![0, 0, 0, k, 1], ![0, 0, 0, 1, 0]]

private theorem path_based (mixed : Bool) (l h k : Polynomial ℂ)
    (hl : l.coeff 0 = 0) (hh : h.coeff 0 = if mixed then 1 else 0)
    (hk : k.coeff 0 = if mixed then -1 else 0) :
    (path l h k).BasedAt (binaryWitness mixed) := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun z => z.elim0) j) j
    all_goals
      constructor <;> funext i <;> fin_cases i <;> cases mixed <;>
        simp_all [path, binaryWitness, firstGate, operands, inputForm, AffineForm.select, inputSlot,
          lastCases_two_one, lastCases_two_zero, lastCases_one_zero]
  · intro i j
    fin_cases i <;> fin_cases j <;> cases mixed <;>
      simp_all [path, binaryWitness, registerForm, AffineForm.select, registerSlot]

private noncomputable abbrev CP := Polynomial.C (R := Polynomials 2)
private noncomputable abbrev liftP := Polynomial.map (C : ℂ →+* Polynomials 2)

private theorem path_output (l h k : Polynomial ℂ) :
    (path l h k).output =
      ![(CP (X 0) + liftP l * CP (X 1)) * (CP (X 0) + liftP h * CP (X 1)) +
          liftP k * (CP (X 0) * CP (X 1)), CP (X 0) * CP (X 1)] := by
  funext i
  fin_cases i <;>
    simp [path, PolynomialFamily.output, evaluateForm, evaluateStages, StageForms.prefix, valueBasis,
      Fin.sum_univ_succ, Fin.addCases, liftP, CP, lastCases_two_one, lastCases_two_zero, lastCases_one_zero]; ring

noncomputable def minimalPathTarget (u : Polynomial (Polynomials 2)) :
    Fin 2 → Polynomial (Polynomials 2) :=
  ![Polynomial.C (X 0 ^ 2) + Polynomial.C (X 1 ^ 2) * u, Polynomial.C (X 0 * X 1)]

theorem binaryWitness_mixed_path (q : Polynomial ℂ) (hq : q.coeff 0 = 0) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      f.output = minimalPathTarget (q.map (C : ℂ →+* Polynomials 2)) := by
  refine ⟨path q 1 (-(1 + q)), ?_, ?_⟩
  · apply path_based <;> simp [hq]
  · rw [path_output]
    funext i
    fin_cases i <;> simp [minimalPathTarget, liftP, CP, map_mul, map_pow]; ring

theorem binaryWitness_exact_linear_path :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      f.output = minimalPathTarget Polynomial.X := by
  simpa [liftP] using binaryWitness_mixed_path Polynomial.X (by simp)

theorem binaryWitness_mixed_ramified_path :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      f.output = minimalPathTarget (Polynomial.X ^ 2) := by
  have h := binaryWitness_mixed_path (Polynomial.X ^ 2) (by simp [Polynomial.coeff_X_pow])
  have hmap : (Polynomial.X ^ 2 : Polynomial ℂ).map (C : ℂ →+* Polynomials 2) = Polynomial.X ^ 2 := by
    change Polynomial.mapRingHom (C : ℂ →+* Polynomials 2) (Polynomial.X ^ 2) = _
    rw [map_pow]
    simp
  rwa [hmap] at h

theorem binaryWitness_no_exact_linear_path (f : PolynomialFamily 2 2 (Fin 2))
    (h : f.BasedAt (binaryWitness false)) :
    f.output ≠ minimalPathTarget Polynomial.X := by
  intro hf
  apply binaryWitness_obstructed
  apply (obstruction_zero_iff _ _).mpr
  refine ⟨f.direction, fun i => ?_⟩
  rw [← J_eq_dual, ← f.output_coeff_one h, hf]
  fin_cases i <;> simp [binaryTarget, minimalPathTarget, -map_pow, -map_mul]

theorem binaryWitness_exact_ramified_path :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness false) ∧
      f.output = minimalPathTarget (Polynomial.X ^ 2) := by
  let a : Polynomial ℂ := Polynomial.C Complex.I * Polynomial.X
  refine ⟨path a (-a) 0, ?_, ?_⟩
  · apply path_based <;> simp [a]
  · rw [path_output]
    funext i
    fin_cases i
    · simp [minimalPathTarget, a, liftP, CP, map_pow, map_mul]
      have hi : CP (C Complex.I) ^ 2 = -1 := by
        rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
      linear_combination - (Polynomial.X ^ 2 * CP (X 1) ^ 2) * hi
    · simp [minimalPathTarget, CP]

end Incidence.ProductWitnessTangent
