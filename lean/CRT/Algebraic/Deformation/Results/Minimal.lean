module

public import CRT.Algebraic.Deformation.SlotForms
public import CRT.Algebraic.Programs.FilteredSpans

/-!
# Two minimal binary networks and their first variations

The marked readouts agree, while their available register variations differ.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- Multiply the first input by itself or by the sum of the inputs. -/
noncomputable def firstGate (mixed : Bool) : Program 2 1 :=
  Program.empty.push (inputForm 0 0) (if mixed then inputForm 0 0 + inputForm 0 1 else inputForm 0 0)

/-- Two products with a common second readout and an optional first-readout subtraction. -/
noncomputable def binaryWitness (mixed : Bool) : TupleProgram 2 2 (Fin 2) :=
  ⟨(firstGate mixed).push (inputForm 1 0) (inputForm 1 1),
    ![if mixed then registerForm 1 - registerForm 0 else registerForm 1, registerForm 0]⟩

/-- Both marked networks return the same square and cross term. -/
theorem binaryWitness_output (mixed : Bool) :
    (binaryWitness mixed).output = fun i => X 0 * X i := by
  funext i
  cases mixed <;> fin_cases i <;>
    simp [binaryWitness, firstGate, TupleProgram.output, Program.output, Program.registers]; ring

theorem binaryWitness_minimum (q : TupleProgram 2 t (Fin 2))
    (h : q.output = (binaryWitness false).output) : 2 ≤ t := by
  rw [binaryWitness_output] at h
  exact (linear_factor_coordinate_tuple_exact (isHomogeneous_X ℂ (0 : Fin 2)) (X_ne_zero _)).2 t q h

private theorem binaryWitness_span_le (mixed : Bool) {W : Submodule ℂ (Polynomials 2)}
    (ha : (Program.empty : Program 2 0).span ≤ W) (hx : X 0 * X 0 ∈ W) (hy : X 0 * X 1 ∈ W) :
    (binaryWitness mixed).program.span ≤ W := by
  apply span_push_le
  · apply span_push_le _ _ _ _ ha
    cases mixed
    · simpa [Program.output] using hx
    · simp [Program.output, mul_add]
      exact W.add_mem hx hy
  · simpa [Program.output] using hy

theorem binaryWitness_same_span : (binaryWitness false).program.span = (binaryWitness true).program.span := by
  have h (a b : Bool) : (binaryWitness a).program.span ≤ (binaryWitness b).program.span := by
    apply binaryWitness_span_le
    · exact (Program.span_push _ _ _).trans (Program.span_push _ _ _)
    · exact ((binaryWitness b).program.mem_span_iff _).mpr
        ⟨(binaryWitness b).readout 0, congrFun (binaryWitness_output b) 0⟩
    · exact ((binaryWitness b).program.mem_span_iff _).mpr
        ⟨(binaryWitness b).readout 1, congrFun (binaryWitness_output b) 1⟩
  exact le_antisymm (h false true) (h true false)

private noncomputable def yyCoeff : Polynomials 2 →ₗ[ℂ] ℂ where
  toFun f := f.coeff (Finsupp.single (1 : Fin 2) 2)
  map_add' := fun _ _ => rfl
  map_smul' := fun c f => coeff_smul _ c f

private theorem yyCoeff_x_mul (f : Polynomials 2) : yyCoeff (X 0 * f) = 0 := by
  change (X (0 : Fin 2) * f).coeff (Finsupp.single 1 2) = 0
  rw [coeff_X_mul']
  simp

private theorem yyCoeff_on_span :
    (binaryWitness false).program.span ≤ LinearMap.ker yyCoeff := by
  apply binaryWitness_span_le
  · intro f hf
    obtain ⟨g, hg⟩ := ((Program.empty : Program 2 0).mem_span_iff _).mp hf
    have hd := (Program.empty : Program 2 0).output_degree_le g
    rw [hg] at hd
    apply LinearMap.mem_ker.mpr
    exact coeff_eq_zero_of_totalDegree_lt (hd.trans_lt (by simp))
  · exact LinearMap.mem_ker.mpr (yyCoeff_x_mul _)
  · exact LinearMap.mem_ker.mpr (yyCoeff_x_mul _)

noncomputable def binaryTarget : Fin 2 → Polynomials 2 := ![X 1 ^ 2, 0]

theorem binaryWitness_obstructed : obstruction (binaryWitness false) binaryTarget ≠ 0 := by
  intro ho
  obtain ⟨d, hd⟩ := (obstruction_zero_iff _ _).mp ho
  have h := (J_eq_dual _ _ 0).trans (hd 0)
  rw [J_apply] at h
  change formVariation (registerForm 1) (d.2 0) (binaryWitness false).program.registers
    (registerDerivative (binaryWitness false).program d.1) = X 1 ^ 2 at h
  rw [formVariation_register] at h
  have hv : registerDerivative (binaryWitness false).program d.1 1 =
      AffineForm.eval (d.1.prefix 0).1 Program.empty.registers * X 0 +
      AffineForm.eval (d.1.prefix 0).2 Program.empty.registers * X 0 := by
    change registerDerivative ((firstGate false).push _ _) d.1 (Fin.succ (0 : Fin 1)) = _
    rw [registerDerivative_push, Fin.cons_succ]
    unfold firstGate
    simp [firstRegisterDerivative]
  rw [hv] at h
  have hp : (d.2 0).eval (binaryWitness false).program.registers ∈ (binaryWitness false).program.span :=
    ((binaryWitness false).program.mem_span_iff _).mpr ⟨_, rfl⟩
  have hc := congrArg yyCoeff h
  rw [map_add, map_add, LinearMap.mem_ker.mp (yyCoeff_on_span hp)] at hc
  have hm (f : Polynomials 2) : yyCoeff (f * X 0) = 0 := by
    rw [mul_comm]
    exact yyCoeff_x_mul f
  simp only [hm, add_zero] at hc
  change 0 = (X (1 : Fin 2) ^ 2 : Polynomials 2).coeff (Finsupp.single 1 2) at hc
  rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl] at hc
  exact zero_ne_one hc

private noncomputable def mixedStages : StageForms 2 2 ℂ :=
  Fin.lastCases (0, 0) (stageDirection (inputForm 0 1) 0)

private theorem mixedStages_last :
    mixedStages (Fin.last 1) = (0, 0) := by
  unfold mixedStages
  rw [Fin.lastCases_last]

private theorem mixedStages_prefix :
    mixedStages.prefix = stageDirection (inputForm 0 1) 0 := by
  funext j
  simp only [mixedStages, StageForms.prefix, Fin.lastCases_castSucc]

private noncomputable def mixedDirection : Direction 2 2 (Fin 2) :=
  ⟨mixedStages, ![-registerForm 0, 0]⟩

private theorem mixed_newest_derivative : registerDerivative (binaryWitness true).program mixedDirection.1 0 = 0 := by
  change registerDerivative ((firstGate true).push (inputForm 1 0) (inputForm 1 1)) mixedStages 0 = 0
  rw [registerDerivative_push, Fin.cons_zero, mixedStages_last]
  simp

private theorem mixed_earlier_derivative :
    registerDerivative (binaryWitness true).program mixedDirection.1 1 = X 1 * (X 0 + X 1) := by
  change registerDerivative ((firstGate true).push _ _) mixedStages (Fin.succ (0 : Fin 1)) = _
  rw [registerDerivative_push, Fin.cons_succ, mixedStages_prefix]
  unfold firstGate
  rw [ite_eq_left rfl, firstRegisterDerivative, stageDirection_zero]
  simp

private theorem formVariation_register_sub (i j : Fin t) (df : AffineForm r t)
    (v dv : Fin t → Polynomials r) :
    formVariation (registerForm i - registerForm j) df v dv = df.eval v + (dv i - dv j) := by
  rw [formVariation]
  have he (k : Fin t) : ∑ u, registerForm (r := r) k u • tangentBasis dv u = dv k := by
    have h := formVariation_register k (0 : AffineForm r t) v dv
    simpa [formVariation] using h
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, he]

theorem binaryWitness_lifts : obstruction (binaryWitness true) binaryTarget = 0 := by
  apply (obstruction_zero_iff _ _).mpr
  refine ⟨mixedDirection, fun i => ?_⟩
  rw [← J_eq_dual, J_apply]
  fin_cases i
  · change formVariation (registerForm 1 - registerForm 0) (-registerForm 0)
      (binaryWitness true).program.registers
      (registerDerivative (binaryWitness true).program mixedDirection.1) = X 1 ^ 2
    rw [formVariation_register_sub, mixed_newest_derivative, mixed_earlier_derivative]
    have he : (binaryWitness true).program.registers 0 = X 0 * X 1 := by
      simp [binaryWitness, Program.registers]
    have hneg : (-registerForm (r := 2) (0 : Fin 2)).eval (binaryWitness true).program.registers =
        -(X 0 * X 1) := by
      rw [← zero_sub, eval_sub_form, eval_zero_form, eval_registerForm, he, zero_sub]
    rw [hneg]
    ring
  · change formVariation (registerForm 0) 0 (binaryWitness true).program.registers
      (registerDerivative (binaryWitness true).program mixedDirection.1) = 0
    simp [mixed_newest_derivative]

theorem binaryWitness_different_images :
    LinearMap.range (J (binaryWitness false)) ≠ LinearMap.range (J (binaryWitness true)) := by
  intro h
  obtain ⟨d, hd⟩ := (obstruction_zero_iff _ _).mp binaryWitness_lifts
  have hm : binaryTarget ∈ LinearMap.range (J (binaryWitness true)) :=
    ⟨d, funext fun i => (J_eq_dual _ _ i).trans (hd i)⟩
  rw [← h] at hm
  obtain ⟨e, he⟩ := hm
  exact binaryWitness_obstructed ((obstruction_zero_iff _ _).mpr
    ⟨e, fun i => (J_eq_dual _ _ i).symm.trans (congrFun he i)⟩)

end Incidence.ProductWitnessTangent
