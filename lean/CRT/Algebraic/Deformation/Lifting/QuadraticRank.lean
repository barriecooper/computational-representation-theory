module

public import CRT.Algebraic.Deformation.Lifting.CoefficientGeometry
public import CRT.Algebraic.Deformation.AffineTransport

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Topology

/-- A degree-bounded coefficient vector determines evaluation by a finite
linear combination, even for points in the closure of the witness image. -/
noncomputable def boxEval {r t : Nat} (z : Fin r → ℂ) (c : DegreeBox r t → ℂ) : ℂ :=
  ∑ e, c e * ∏ j, z j ^ (e j).val

theorem boxEval_continuous {r t : Nat} (z : Fin r → ℂ) :
    Continuous (boxEval (t := t) z) := by
  unfold boxEval
  fun_prop

theorem boxExponent_injective (r t : Nat) : Function.Injective (@boxExponent r t) := by
  intro a b h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  funext i
  exact Fin.ext (congrFun he i)

theorem boxEval_polynomial {f : Polynomials r} (degree : f.totalDegree ≤ 2 ^ t) (z : Fin r → ℂ) :
    boxEval (t := t) z (fun e => f.coeff (boxExponent e)) = eval z f := by
  classical
  rw [eval_eq']
  let E := Finset.univ.image (@boxExponent r t)
  have hs : f.support ⊆ E := by
    intro m hm
    obtain ⟨e, rfl⟩ := supported_in_box degree (mem_support_iff.mp hm)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  rw [Finset.sum_subset hs (fun m _ hm => by simp [notMem_support_iff.mp hm])]
  unfold boxEval
  change _ = ∑ m ∈ E, f.coeff m * ∏ j, z j ^ m j
  rw [Finset.sum_image (fun _ _ _ _ h => boxExponent_injective r t h)]
  rfl

theorem boxEval_output (p : TupleProgram r t ι) (i : ι) (z : Fin r → ℂ) :
    boxEval z (fun e => coordinates p (i, e)) = eval z (p.output i) :=
  boxEval_polynomial (output_degree_bound p i) z

private theorem eval_form (f : AffineForm r t) (v : Fin t → Polynomials r) (x : Fin r → ℂ) :
    eval x (f.eval v) =
      f (constantSlot r t) + (∑ j, f (inputSlot t j) * x j) +
        ∑ j, f (registerSlot j) * eval x (v j) := by
  rw [← evaluateForm_baseline, evaluateForm_map]
  simp only [Function.comp_def, eval_X, eval_C]
  exact evaluateForm_slots x f (fun j => eval x (v j))

/-- Polarization by second differences at basis vectors. For degree at
most two this is the symmetric matrix of the quadratic part, scaled so
that diagonal entries are twice the square coefficients. -/
def polarMatrix {r : Nat} {K : Type*} [AddGroup K] (f : (Fin r → ℂ) → K) : Matrix (Fin r) (Fin r) K :=
  fun i j => f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) -
    f (Pi.single j 1) + f 0

theorem polarMatrix_one_product (p : TupleProgram r 1 Unit) :
    ∃ (L H : Fin r → ℂ) (c : ℂ), polarMatrix (fun z => eval z (p.output ())) =
      Matrix.of (fun i j => c * (L i * H j + H i * L j)) := by
  obtain ⟨p, g⟩ := p
  cases p with
  | push prev l h =>
    cases prev
    let L (i : Fin r) := l (inputSlot 0 i)
    let H (i : Fin r) := h (inputSlot 0 i)
    let G (i : Fin r) := g () (inputSlot 1 i)
    let c := g () (registerSlot 0)
    have he (z : Fin r → ℂ) :
        eval z ((⟨Program.push Program.empty l h, g⟩ : TupleProgram r 1 Unit).output ()) =
          g () (constantSlot r 1) + (∑ i, G i * z i) +
            c * ((l (constantSlot r 0) + ∑ i, L i * z i) *
              (h (constantSlot r 0) + ∑ i, H i * z i)) := by
      unfold TupleProgram.output Program.output
      rw [eval_form]
      simp only [Fin.sum_univ_one, Program.registers, Fin.cons_zero, map_mul, eval_form,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, c, G, L, H]
    refine ⟨L, H, c, ?_⟩
    ext i j
    simp only [polarMatrix, he, Pi.add_apply, Pi.zero_apply, mul_add, mul_zero,
        Finset.sum_add_distrib, Finset.sum_const_zero, Finset.mul_sum, Matrix.of_apply]
    simp [Pi.single_apply, mul_ite]
    ring
theorem polarMatrix_det_one_product (p : TupleProgram 3 1 Unit) :
    (polarMatrix (fun z => eval z (p.output ()))).det = 0 := by
  obtain ⟨L, H, c, h⟩ := polarMatrix_one_product p
  rw [h, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

/-- The same obstruction is an explicit polynomial in the finite
coefficient coordinates, so it also applies to their Zariski closure. -/
noncomputable def polarDetPolynomial : MvPolynomial (Unit × DegreeBox 3 1) ℂ :=
  (polarMatrix (fun z => ∑ e : DegreeBox 3 1,
    X ((), e) * C (∏ j, z j ^ (e j).val))).det

theorem eval_polarDetPolynomial (c : Unit × DegreeBox 3 1 → ℂ) :
    eval c polarDetPolynomial = (polarMatrix (fun z => boxEval z (fun e => c ((), e)))).det := by
  unfold polarDetPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [polarMatrix, boxEval, map_sum, Matrix.map_apply]

/-- The determinant vanishes throughout the Euclidean coefficient closure
of the one-product witness image. -/
theorem polarMatrix_det_one_product_closure
    (c : DegreeBox 3 1 → ℂ)
    (hc : c ∈ closure (Set.range fun p : TupleProgram 3 1 Unit => fun e => coordinates p ((), e))) :
    (polarMatrix (fun z => boxEval z c)).det = 0 := by
  let score (d : DegreeBox 3 1 → ℂ) := (polarMatrix (fun z => boxEval z d)).det
  have ht : Continuous score := by
    have hentry (i j : Fin 3) : Continuous (fun d : DegreeBox 3 1 → ℂ =>
        polarMatrix (fun z => boxEval z d) i j) :=
      (((boxEval_continuous _).sub (boxEval_continuous _)).sub
        (boxEval_continuous _)).add (boxEval_continuous _)
    unfold score
    simp only [Matrix.det_fin_three]
    fun_prop
  apply closure_minimal _ (isClosed_eq ht continuous_const) hc
  rintro _ ⟨p, rfl⟩
  change (polarMatrix (fun z => boxEval z (fun e => coordinates p ((), e)))).det = 0
  simp only [boxEval_output]
  exact polarMatrix_det_one_product p

end Incidence.ProductWitnessTangent
