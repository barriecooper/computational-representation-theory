module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Lifting.ExactImage
public import CRT.Algebraic.Deformation.Results.MinimalPath
public import CRT.Algebraic.Programs.SemanticSupportOverlap

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateFiltration MELMultivariateArithmetic ProjectiveProductPrograms SemanticSupportOverlap

/-- The same output family is obstructed at one marked witness and
realized by an exact path based at the other. -/
theorem marked_output_family_control :
    (∀ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness false) →
      f.output ≠ minimalPathTarget Polynomial.X) ∧
    (∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      f.output = minimalPathTarget Polynomial.X) :=
  ⟨binaryWitness_no_exact_linear_path, binaryWitness_exact_linear_path⟩

theorem quadratic_Q_two_products : (fun _ : Unit => Q) ∈ ExactOutput 3 2 Unit := by
  obtain ⟨t, ht, p, hp⟩ := I_exact.mpr (le_refl 2)
  have hQ : Q ∈ I :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton Q))
  obtain ⟨f, hf⟩ := (p.mem_span_iff Q).mp (hp hQ)
  apply exactOutput_mono 3 Unit ht
  exact ⟨⟨p, fun _ => f⟩, funext fun _ => hf⟩

theorem quadratic_Q_polar :
    polarMatrix (fun z => eval z Q) = Matrix.diagonal (fun _ : Fin 3 => (2 : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [polarMatrix, Q, square, Matrix.diagonal, Pi.single_apply, Pi.add_apply]

theorem quadratic_Q_degree : Q.totalDegree ≤ 2 ^ 1 := by
  simp only [pow_one, Q]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le <;> simp [square]
  · simp [square]

/-- Three squares are attainable at two products and excluded from the
coefficientwise closure at one product. -/
theorem quadratic_Q_not_border_one :
    (fun e : DegreeBox 3 1 => Q.coeff (boxExponent e)) ∉
      closure (Set.range fun p : TupleProgram 3 1 Unit => fun e => coordinates p ((), e)) := by
  intro h
  have score := polarMatrix_det_one_product_closure _ h
  simp only [boxEval_polynomial quadratic_Q_degree, quadratic_Q_polar, Matrix.det_diagonal,
    Fin.prod_univ_three] at score
  norm_num at score

theorem quadratic_Q_not_zariski_border_one :
    (fun e : Unit × DegreeBox 3 1 => Q.coeff (boxExponent e.2)) ∉ equationClosure 3 1 Unit := by
  intro h
  have hz := h polarDetPolynomial (by
    rintro _ ⟨p, rfl⟩
    rw [eval_polarDetPolynomial]
    simpa only [boxEval_output] using polarMatrix_det_one_product p)
  rw [eval_polarDetPolynomial] at hz
  simp only [boxEval_polynomial quadratic_Q_degree, quadratic_Q_polar, Matrix.det_diagonal,
    Fin.prod_univ_three] at hz
  norm_num at hz

theorem three_squares_minimum (ambient : ℕ) (hbox : 2 ≤ 2 ^ ambient) :
    IsLeast {t | coefficientsInBox (ambient := ambient) (diagonalQuadratic 3) ∈
      closure (Set.range (fun p : TupleProgram 3 t Unit => scalarCoordinatesIn ambient p))} 2 := by
  have h := quadratic_minimum_border_budget (diagonalQuadratic_homogeneous 3).totalDegree_le hbox
  rw [show quadraticPolarization (diagonalQuadratic 3) = polarization (diagonalQuadratic 3) from by
    rw [quadraticPolarization, homogeneousComponent_eq_self (diagonalQuadratic_homogeneous 3)]] at h
  have hr : (polarization (diagonalQuadratic 3)).rank = 3 := by
    simpa only [quadraticPolarization, homogeneousComponent_eq_self (diagonalQuadratic_homogeneous 3)]
      using diagonalQuadratic_rank 3
  rw [hr] at h
  exact h

def cancelSquare : Program 1 1 :=
  .push .empty (inputForm 0 0) (inputForm 0 0)

def cancelFourth : Program 1 2 :=
  .push cancelSquare (registerForm 0) (registerForm 0)

/-- A witness that computes two fourth powers and subtracts them at readout. -/
def cancellationProgram : TupleProgram 1 3 Unit :=
  ⟨.push cancelFourth (registerForm 1) (registerForm 1),
    fun _ => registerForm 2 + registerForm 0 - registerForm 1⟩

theorem cancellation_program_control :
    cancellationProgram.program.registers 0 = (X 0 : Polynomials 1) ^ 4 ∧
    cancellationProgram.program.registers 1 = (X 0 : Polynomials 1) ^ 4 ∧
    cancellationProgram.output () = (X 0 : Polynomials 1) ^ 2 := by
  have hsq : cancelSquare.registers 0 = (X 0 : Polynomials 1) ^ 2 := by
    change (inputForm 0 0).eval _ * (inputForm 0 0).eval _ = _
    rw [eval_inputForm, pow_two]
  have hf : cancelFourth.registers 0 = (X 0 : Polynomials 1) ^ 4 := by
    change (registerForm 0).eval cancelSquare.registers *
      (registerForm 0).eval cancelSquare.registers = _
    rw [eval_registerForm, hsq]
    ring
  have hprev : cancelFourth.registers 1 = (X 0 : Polynomials 1) ^ 2 := hsq
  have h0 : cancellationProgram.program.registers 0 = (X 0 : Polynomials 1) ^ 4 := by
    change (registerForm 1).eval cancelFourth.registers *
      (registerForm 1).eval cancelFourth.registers = _
    rw [eval_registerForm, hprev]
    ring
  have h1 : cancellationProgram.program.registers 1 = (X 0 : Polynomials 1) ^ 4 := hf
  have h2 : cancellationProgram.program.registers 2 = (X 0 : Polynomials 1) ^ 2 := hprev
  have hsub {t} (a b : AffineForm 1 t) (v : Fin t → Polynomials 1) :
      (a - b).eval v = a.eval v - b.eval v := by
    simp [AffineForm.eval, sub_smul, Finset.sum_sub_distrib]
  refine ⟨h0, h1, ?_⟩
  change ((registerForm 2 + registerForm 0 - registerForm 1).eval
    cancellationProgram.program.registers) = _
  rw [hsub, eval_add_form]
  simp only [eval_registerForm, h0, h1, h2, add_sub_cancel_right]

end Incidence.ProductWitnessTangent
