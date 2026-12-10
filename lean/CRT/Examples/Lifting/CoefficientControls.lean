module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Lifting.ExactImage
public import CRT.Algebraic.Deformation.Results.MinimalPath
public import CRT.Algebraic.Programs.SemanticSupportOverlap

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic ProjectiveProductPrograms SemanticSupportOverlap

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

end Incidence.ProductWitnessTangent
