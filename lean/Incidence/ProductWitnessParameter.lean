module

public import Incidence.Algebraic.Deformation.Results.ZeroProduct

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- All variable coefficients are polynomials in one parameter over ℂ.
The arithmetic inputs x_i remain fixed. -/
structure PolynomialFamily (r t : ℕ) (ι : Type) where
  stages : StageForms r t (Polynomial ℂ)
  readout : ι → Fin (1 + (r + t)) → Polynomial ℂ

noncomputable def PolynomialFamily.output (f : PolynomialFamily r t ι) (i : ι) :
    Polynomial (Polynomials r) :=
  let φ := Polynomial.mapRingHom (C : ℂ →+* Polynomials r)
  let x := fun j => Polynomial.C (X j)
  evaluateForm x (φ ∘ f.readout i)
    (evaluateStages x (fun j => (φ ∘ (f.stages j).1, φ ∘ (f.stages j).2)))

def PolynomialFamily.BasedAt (f : PolynomialFamily r t ι) (p : TupleProgram r t ι) : Prop :=
  (∀ j, (fun k => ((f.stages j).1 k).coeff 0) = (operands p.program j).1 ∧
        (fun k => ((f.stages j).2 k).coeff 0) = (operands p.program j).2) ∧
  ∀ i k, (f.readout i k).coeff 0 = p.readout i k

noncomputable def PolynomialFamily.direction (f : PolynomialFamily r t ι) : Direction r t ι :=
  ⟨fun j => (fun k => ((f.stages j).1 k).coeff 1, fun k => ((f.stages j).2 k).coeff 1),
    fun i k => (f.readout i k).coeff 1⟩

/-- The constant and linear coefficients form a ring homomorphism to dual numbers. -/
noncomputable def firstJet {R : Type*} [CommSemiring R] :
    Polynomial R →+* DualNumber R where
  toFun f := ⟨f.coeff 0, f.coeff 1⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext
    · change (1 : Polynomial R).coeff 0 = 1
      exact AddMonoidAlgebra.coeff_one_zero
    · exact Polynomial.coeff_one.trans (by simp)
  map_add' := by intro a b; apply TrivSqZeroExt.ext <;> rfl
  map_mul' := by
    intro a b
    apply TrivSqZeroExt.ext
    · exact Polynomial.mul_coeff_zero _ _
    · change (a * b).coeff 1 =
        (⟨a.coeff 0, a.coeff 1⟩ : DualNumber R).fst * b.coeff 1 + a.coeff 1 * b.coeff 0
      rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
      simp

theorem firstJet_map_scalar (f : Polynomial ℂ) :
    firstJet (f.map (C : ℂ →+* Polynomials r)) = liftScalar (f.coeff 0) (f.coeff 1) := by
  apply TrivSqZeroExt.ext
  · exact Polynomial.coeff_map _ _
  · exact Polynomial.coeff_map _ _

theorem firstJet_C (v : Polynomials r) :
    firstJet (Polynomial.C v) = liftValue v 0 := by
  apply TrivSqZeroExt.ext
  · exact Polynomial.coeff_C_zero
  · change (Polynomial.C v).coeff 1 = 0
    simp

theorem PolynomialFamily.output_jet {f : PolynomialFamily r t ι} {p : TupleProgram r t ι}
    (h : f.BasedAt p) (i : ι) :
    firstJet (f.output i) = dualOutput p f.direction i := by
  unfold PolynomialFamily.output
  rw [evaluateForm_map]
  have hx : (firstJet ∘ fun j : Fin r => Polynomial.C (X j : Polynomials r)) =
      fun j => liftValue (X j) 0 := funext fun j => firstJet_C (X j)
  have hc : (firstJet ∘ Polynomial.mapRingHom (C : ℂ →+* Polynomials r) ∘ f.readout i) =
      fun j => liftScalar (r := r) (p.readout i j) (f.direction.2 i j) := by
    funext j
    change firstJet ((f.readout i j).map C) = _
    rw [firstJet_map_scalar, h.2 i j]
    rfl
  have hs : (firstJet ∘ evaluateStages (fun j : Fin r => Polynomial.C (X j))
      (fun j => (Polynomial.mapRingHom (C : ℂ →+* Polynomials r) ∘ (f.stages j).1,
        Polynomial.mapRingHom (C : ℂ →+* Polynomials r) ∘ (f.stages j).2))) =
      dualRegisters p.program f.direction.1 := by
    change (fun j => firstJet (evaluateStages (fun k : Fin r => Polynomial.C (X k))
      (fun k => (Polynomial.mapRingHom (C : ℂ →+* Polynomials r) ∘ (f.stages k).1,
        Polynomial.mapRingHom (C : ℂ →+* Polynomials r) ∘ (f.stages k).2)) j)) = _
    rw [evaluateStages_map, hx]
    unfold dualRegisters
    congr 1
    funext j
    apply Prod.ext <;> funext k
    · change firstJet (((f.stages j).1 k).map C) = _
      rw [firstJet_map_scalar, congrFun (h.1 j).1 k]
      rfl
    · change firstJet (((f.stages j).2 k).map C) = _
      rw [firstJet_map_scalar, congrFun (h.1 j).2 k]
      rfl
  rw [hx, hc, hs]
  rfl

theorem PolynomialFamily.output_coeff_one {f : PolynomialFamily r t ι} {p : TupleProgram r t ι}
    (h : f.BasedAt p) (i : ι) : (f.output i).coeff 1 = J p f.direction i := by
  rw [J_eq_dual]
  exact congrArg TrivSqZeroExt.snd (f.output_jet h i)

/-- The obstruction at the zero-zero coefficient point holds for arbitrary
polynomial scalar coefficient paths based there. -/
theorem no_polynomial_xy_lift_at_zeroZero (f : PolynomialFamily 2 1 Unit)
    (h : f.BasedAt zeroZero) :
    f.output () ≠ Polynomial.C (X 0 * X 1 : Polynomials 2) * Polynomial.X := by
  intro he
  apply xy_obstructed_at_zeroZero
  apply (obstruction_zero_iff _ _).mpr
  refine ⟨f.direction, fun i => ?_⟩
  cases i
  rw [← J_eq_dual, ← f.output_coeff_one h, he, Polynomial.coeff_C_mul_X, ite_eq_left rfl]

noncomputable def linearPath (a b : ℂ) : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X

/-- A coefficient direction always comes from a polynomial coefficient
path. Higher output terms of that path are unconstrained. -/
noncomputable def affinePath (p : TupleProgram r t ι) (d : Direction r t ι) :
    PolynomialFamily r t ι where
  stages j := (fun k => linearPath ((operands p.program j).1 k) ((d.1 j).1 k),
    fun k => linearPath ((operands p.program j).2 k) ((d.1 j).2 k))
  readout i k := linearPath (p.readout i k) (d.2 i k)

theorem affinePath_based (p : TupleProgram r t ι) (d : Direction r t ι) :
    (affinePath p d).BasedAt p := by
  constructor
  · intro j
    constructor <;> funext k <;> simp [affinePath, linearPath]
  · intro i k
    simp [affinePath, linearPath]

theorem affinePath_direction (p : TupleProgram r t ι) (d : Direction r t ι) :
    (affinePath p d).direction = d := by
  apply Prod.ext <;> funext j
  · apply Prod.ext <;> funext k <;> simp [affinePath, PolynomialFamily.direction, linearPath]
  · funext k
    simp [affinePath, PolynomialFamily.direction, linearPath]

noncomputable def selectedCoeff {S : Type*} [Zero S] (q : S) (i : Fin n) : Fin n → S :=
  fun j => if j = i then q else 0

private theorem evaluate_selected {S : Type*} [Semiring S] (q : S) (i : Fin (1 + (r + t)))
    (x : Fin r → S) (v : Fin t → S) :
    evaluateForm x (selectedCoeff q i) v = q * valueBasis x v i := by
  classical
  unfold evaluateForm selectedCoeff
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem map_selected {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T)
    (q : S) (i : Fin n) : φ ∘ selectedCoeff q i = selectedCoeff (φ q) i := by
  funext j
  by_cases hj : j = i <;> simp [selectedCoeff, hj]

private noncomputable def twoInputPath (l h : Polynomial ℂ) : PolynomialFamily 2 1 Unit :=
  ⟨Fin.lastCases (selectedCoeff l (inputSlot 0 0), selectedCoeff h (inputSlot 0 1))
    (fun i : Fin 0 => i.elim0), fun _ => selectedCoeff 1 (registerSlot (r := 2) 0)⟩

private theorem twoInputPath_output (l h : Polynomial ℂ) :
    (twoInputPath l h).output () =
      l.map C * h.map C * Polynomial.C (X 0 * X 1 : Polynomials 2) := by
  unfold PolynomialFamily.output twoInputPath
  simp only [map_selected, map_one, evaluate_selected, valueBasis, registerSlot, Fin.addCases_right,
    one_mul, evaluateStages, Fin.lastCases_last, Fin.cons_zero]
  simp only [inputSlot, Fin.addCases_right]
  change l.map C * Polynomial.C (X 0) * (h.map C * Polynomial.C (X 1)) =
    l.map C * h.map C * Polynomial.C (X 0 * X 1)
  rw [map_mul]
  ring

private theorem twoInputPath_based (l h : Polynomial ℂ) :
    (twoInputPath l h).BasedAt (singleProduct
      (selectedCoeff (l.coeff 0) (inputSlot 0 0)) (selectedCoeff (h.coeff 0) (inputSlot 0 1))) := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => i.elim0) j
    have hc (q : Polynomial ℂ) (s k : Fin (1 + (2 + 0))) :
        (selectedCoeff q s k).coeff 0 = selectedCoeff (q.coeff 0) s k := by
      by_cases h : k = s <;> simp [selectedCoeff, h]
    constructor <;> funext k <;> simp only [twoInputPath, singleProduct, operands, Fin.lastCases_last, hc]
  · intro i k
    by_cases hk : k = registerSlot (r := 2) 0
    · simp [twoInputPath, singleProduct, registerForm, AffineForm.select, selectedCoeff, hk]
    · simp [twoInputPath, singleProduct, registerForm, AffineForm.select, selectedCoeff, hk]

/-- Two operands with zero constant coefficient give a nonzero order-two
output in this actual family based at the zero-zero witness. -/
theorem polynomial_ramified_lift :
    ∃ f : PolynomialFamily 2 1 Unit, f.BasedAt zeroZero ∧
      f.output () = Polynomial.C (X 0 * X 1 : Polynomials 2) * Polynomial.X ^ 2 := by
  refine ⟨twoInputPath Polynomial.X Polynomial.X, ?_, ?_⟩
  · have h := twoInputPath_based Polynomial.X Polynomial.X
    have hz (i : Fin (1 + (2 + 0))) :
        selectedCoeff (0 : ℂ) i = 0 := by funext j; simp [selectedCoeff]
    simpa [zeroZero, hz] using h
  · rw [twoInputPath_output]
    simp [pow_two, mul_comm]

theorem polynomial_unramified_lift :
    ∃ f : PolynomialFamily 2 1 Unit, f.BasedAt xZero ∧
      f.output () = Polynomial.C (X 0 * X 1 : Polynomials 2) * Polynomial.X := by
  refine ⟨twoInputPath 1 Polynomial.X, ?_, ?_⟩
  · have h := twoInputPath_based 1 Polynomial.X
    have hz (i : Fin (1 + (2 + 0))) :
        selectedCoeff (0 : ℂ) i = 0 := by funext j; simp [selectedCoeff]
    have hs : selectedCoeff (1 : ℂ) (inputSlot 0 (0 : Fin 2)) = inputForm 0 0 := by
      funext j
      simp [selectedCoeff, inputForm, AffineForm.select]
    simpa [xZero, hz, hs] using h
  · rw [twoInputPath_output]
    simp [mul_comm]

end Incidence.ProductWitnessTangent
