module

public import CRT.Algebraic.Deformation.Results.MinimalPath
public import CRT.Algebraic.Deformation.Lifting.CoefficientGeometry
public import CRT.Algebraic.Observation.Placement

/-!
# Finite vertical observations
Extend the two-stage paths of MinimalPath with free affine readout slots.
-/

@[expose] public section
namespace Incidence.ProductWitnessTangent.Experiment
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

private noncomputable def path (l h k A B : Polynomial ℂ) : PolynomialFamily 2 2 (Fin 2) where
  stages := fun j => Fin.lastCases
    ( (![0, 1, 0, 0], ![0, 0, 1, 0]) )
    (fun i => Fin.lastCases (![0, 1, l], ![0, 1, h]) (fun z => z.elim0) i) j
  readout := ![![A, 0, B, k, 1], ![0, 0, 0, 1, 0]]

private theorem path_based (mixed : Bool) (l h k A B : Polynomial ℂ)
    (ha : A.coeff 0 = 0) (hb : B.coeff 0 = 0) (hl : l.coeff 0 = 0) (hh : h.coeff 0 = if mixed then 1 else 0)
    (hk : k.coeff 0 = if mixed then -1 else 0) :
    (path l h k A B).BasedAt (binaryWitness mixed) := by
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

private theorem path_output (l h k A B : Polynomial ℂ) :
    (path l h k A B).output =
      ![(CP (X 0) + liftP l * CP (X 1)) * (CP (X 0) + liftP h * CP (X 1)) +
          liftP A + liftP B * CP (X 1) + liftP k * (CP (X 0) * CP (X 1)), CP (X 0) * CP (X 1)] := by
  funext i
  fin_cases i <;>
    simp [path, PolynomialFamily.output, evaluateForm, evaluateStages, StageForms.prefix, valueBasis,
      Fin.sum_univ_succ, Fin.addCases, liftP, CP, lastCases_two_one, lastCases_two_zero, lastCases_one_zero]; ring

/-- Raw network reading after scalar specialization. -/
noncomputable def read (f : PolynomialFamily 2 2 (Fin 2)) (t y : ℂ) :=
  eval ![0,y] ((f.specialize t).output 0)

/-- Exact response with both affine slots and both first-gate factors. -/
theorem realize (m : Bool) (l h A B : Polynomial ℂ)
    (hl : l.coeff 0 = 0) (hh : h.coeff 0 = if m then 1 else 0)
    (ha : A.coeff 0 = 0) (hb : B.coeff 0 = 0) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness m) ∧
      ∀ t y, read f t y = A.eval t + B.eval t*y + l.eval t*h.eval t*y^2 := by
  refine ⟨path l h (-(l+h)) A B, path_based _ _ _ _ _ _ ha hb hl hh (by cases m <;> simp_all),?_⟩
  intro t y
  rw [read,PolynomialFamily.specialize_output,path_output]
  simp [liftP,CP,Polynomial.eval_add,Polynomial.eval_mul]
  ring

/-- Independently variable slope, curvature, cubic and affine drift. -/
theorem mixed (a b c d e : ℂ) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      ∀ t y, read f t y = t*(a+b*y)+(c*t+d*t^2+e*t^3)*y^2 := by
  obtain ⟨f,p,h⟩ := realize true
    (Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X^2 +
      Polynomial.C e * Polynomial.X^3) 1
    (Polynomial.C a * Polynomial.X) (Polynomial.C b * Polynomial.X)
    (by simp) (by simp) (by simp) (by simp)
  refine ⟨f,p,fun t y => ?_⟩
  rw [h]
  simp
  ring

/-- Both square slots move, without any linear signal. -/
theorem square (d : ℂ) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness false) ∧
      ∀ t y, read f t y = d*t^2*y^2 := by
  obtain ⟨f,p,h⟩ := realize false Polynomial.X (Polynomial.C d * Polynomial.X)
    0 0 (by simp) (by simp) (by simp) (by simp)
  refine ⟨f,p,fun t y => ?_⟩
  rw [h]
  simp
  left; ring

/-- Unit-step data coincide even though the vertical derivatives differ. -/
theorem collision :
    ∃ f g : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      g.BasedAt (binaryWitness false) ∧ ∀ y, read f 1 y = read g 1 y ∧
        HasDerivAt (fun t => read f t y) (y^2) 0 ∧
        HasDerivAt (fun t => read g t y) 0 0 := by
  obtain ⟨f,p,h⟩ := mixed 0 0 1 0 0
  obtain ⟨g,q,k⟩ := square 1
  refine ⟨f,g,p,q,fun y => ?_⟩
  simp only [h,k,zero_mul,zero_add,mul_zero,add_zero,one_mul,one_pow,true_and]
  constructor
  · simpa using (hasDerivAt_id' (0 : ℂ)).mul_const (y^2)
  · simpa using ((hasDerivAt_id' (0 : ℂ)).pow 2).mul_const (y^2)

end Incidence.ProductWitnessTangent.Experiment
