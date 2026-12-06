module

public import Incidence.ProductWitnessQuiver
public import Incidence.ProductWitnessMinimalRanks

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open MvPolynomial Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent
open scoped BigOperators

theorem binary_propagation_zero (mixed : Bool) :
    propagation (binaryWitness mixed).program = 0 := by
  apply Matrix.ext
  intro i j
  change propagation ((firstGate mixed).push (inputForm 1 0) (inputForm 1 1)) i j = 0
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact propagation_last_last _ _ _
    · rw [propagation_last_castSucc]
      fin_cases j
      simp [arrowWeight, inputForm, AffineForm.select, registerSlot, inputSlot]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact propagation_castSucc_last _ _ _ _
    · rw [propagation_castSucc_castSucc]
      exact propagation_zero_of_le _ _ _ (by omega)

theorem binary_same_propagation_different_ranks :
    propagation (binaryWitness false).program = propagation (binaryWitness true).program ∧
    Module.finrank ℂ (LinearMap.range (J (binaryWitness false))) ≠
      Module.finrank ℂ (LinearMap.range (J (binaryWitness true))) := by
  rw [binary_propagation_zero, binary_propagation_zero, binaryWitness_rank false, binaryWitness_rank true]
  decide

private theorem binary_registers_origin (mixed : Bool) (j : Fin 2) :
    aeval (0 : Fin 2 → ℂ) ((binaryWitness mixed).program.registers j) = 0 := by
  cases mixed <;> fin_cases j <;> simp [binaryWitness, firstGate, Program.registers]

private theorem binary_injection_origin (mixed : Bool) (d : StageForms 2 2 ℂ) :
    evaluateTuple (0 : Fin 2 → ℂ) (injection (binaryWitness mixed).program d) = 0 := by
  funext j
  change aeval (0 : Fin 2 → ℂ)
    (injection ((firstGate mixed).push (inputForm 1 0) (inputForm 1 1)) d j) = 0
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [injection_last]
    rcases d (Fin.last 1) with ⟨dl, dh⟩
    rw [localInjection_apply]
    simp
  · rw [injection_castSucc]
    refine Fin.lastCases ?_ (fun j => j.elim0) i
    unfold firstGate
    rw [injection_last]
    rcases d.prefix (Fin.last 0) with ⟨dl, dh⟩
    rw [localInjection_apply]
    cases mixed <;> simp

theorem binary_numericalResponse_origin (mixed : Bool) (d : Direction 2 2 (Fin 2)) (i : Fin 2) :
    numericalResponse (0 : Fin 2 → ℂ) (binaryWitness mixed) d i = d.2 i 0 := by
  have hb := binary_injection_origin mixed d.1
  rw [numericalResponse_transfer, hb, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add,
    evaluateTuple_apply, readoutInjection_apply]
  simp only [AffineForm.eval, smul_eq_C_mul, map_sum, map_mul, aeval_C]
  simp only [Fin.sum_univ_add, basis, Fin.addCases_left, Fin.addCases_right]
  simp only [binary_registers_origin, aeval_X, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, map_one, mul_one, Fin.sum_univ_one]
  rfl

theorem binary_numericalResponse_rank_origin (mixed : Bool) :
    Module.finrank ℂ (LinearMap.range (numericalResponse (0 : Fin 2 → ℂ) (binaryWitness mixed))) = 2 := by
  have h : Function.Surjective (numericalResponse (0 : Fin 2 → ℂ) (binaryWitness mixed)) := by
    intro v
    refine ⟨(0, fun i => v i • AffineForm.select 0), funext fun i => ?_⟩
    rw [binary_numericalResponse_origin]
    simp [AffineForm.select]
  rw [LinearMap.range_eq_top.mpr h, finrank_top]
  simp

noncomputable def firstSquare : Program 1 1 :=
  Program.empty.push (inputForm 0 0) (inputForm 0 0)

/-- The latest gate uses the earlier register at both operand forms, with
a scalar multiplier on its left occurrence. -/
noncomputable def scaledSquare (a : ℂ) : TupleProgram 1 2 Unit :=
  ⟨firstSquare.push (a • registerForm 0) (registerForm 0), fun _ => registerForm 0⟩

private theorem eval_smul (a : ℂ) (f : AffineForm r t) (v : Fin t → Polynomials r) :
    (a • f).eval v = a • f.eval v := by
  simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]

theorem firstSquare_register : firstSquare.registers 0 = (X 0 : Polynomials 1) ^ 2 := by
  simp [firstSquare, Program.registers, pow_two]

theorem scaledSquare_arrow (a : ℂ) :
    propagation (scaledSquare a).program (Fin.last 1) (Fin.castSucc (0 : Fin 1)) =
      C (2 * a) * (X 0 : Polynomials 1) ^ 2 := by
  change propagation (firstSquare.push (a • registerForm 0) (registerForm 0)) (Fin.last 1) _ = _
  rw [propagation_last_castSucc]
  have he : (0 : Fin 1).rev = 0 := rfl
  rw [he]
  rw [arrowWeight, eval_registerForm, eval_smul, eval_registerForm, firstSquare_register]
  have h : registerForm (r := 1) (0 : Fin 1) (registerSlot (0 : Fin 1)) = 1 := by
    simp [registerForm, AffineForm.select]
  simp [Pi.smul_apply, h, smul_eq_C_mul, map_mul, map_ofNat]
  ring

/-- Vary the constant coefficient in the first left operand by one. -/
def upstreamDirection : Direction 1 2 Unit :=
  (Fin.lastCases (0, 0) (stageDirection (AffineForm.select 0) 0), 0)

private theorem upstream_injection (a : ℂ) :
    injection (scaledSquare a).program upstreamDirection.1 = ![X 0, 0] := by
  funext i
  change injection (firstSquare.push (a • registerForm 0) (registerForm 0)) upstreamDirection.1 i = _
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [injection_last]
    have h : upstreamDirection.1 (Fin.last 1) = (0, 0) := by
      unfold upstreamDirection
      dsimp only
      rw [Fin.lastCases_last]
    rw [h]
    change localInjection firstSquare (a • registerForm 0) (registerForm 0) 0 = 0
    exact map_zero _
  · rw [injection_castSucc]
    have h : upstreamDirection.1.prefix = stageDirection (AffineForm.select 0) 0 := by
      funext j
      simp [upstreamDirection, StageForms.prefix]
    rw [h]
    refine Fin.lastCases ?_ (fun j => j.elim0) i
    unfold firstSquare
    rw [injection_last]
    change localInjection Program.empty (inputForm 0 0) (inputForm 0 0)
      (stageDirection (AffineForm.select 0) 0 0) = X 0
    rw [stageDirection_zero, localInjection_apply]
    simp [AffineForm.eval_select, basis, Fin.addCases]

private theorem two_stage_pathSum {S : Type*} [Semiring S] (A : Matrix (Fin 2) (Fin 2) S) :
    pathSum A = 1 + A := by
  simp [pathSum, Finset.sum_range_succ]

theorem scaledSquare_readout (a : ℂ) (v : Fin 2 → Polynomials 1) :
    (readoutPropagation (scaledSquare a) *ᵥ v) () = v (Fin.last 1) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  simp [scaledSquare, readoutPropagation, registerForm, AffineForm.select, registerSlot]

theorem scaledSquare_upstream_response (a : ℂ) :
    J (scaledSquare a) upstreamDirection () = C (2 * a) * (X 0 : Polynomials 1) ^ 3 := by
  have h := congrFun (readout_transfer (scaledSquare a) upstreamDirection) ()
  have hz : upstreamDirection.2 = 0 := rfl
  rw [Pi.add_apply, scaledSquare_readout, upstream_injection, hz, map_zero, Pi.zero_apply, add_zero,
    transfer, two_stage_pathSum, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_one,
    scaledSquare_arrow] at h
  simpa [pow_succ, pow_two, mul_assoc] using h

theorem scaledSquare_active_response :
    J (scaledSquare 1) upstreamDirection () = 2 * (X 0 : Polynomials 1) ^ 3 := by
  rw [scaledSquare_upstream_response]
  simp [map_ofNat]

theorem scaledSquare_zero_upstream_response :
    J (scaledSquare 0) upstreamDirection () = 0 := by
  rw [scaledSquare_upstream_response]
  simp

end Incidence.ProductWitnessQuiver
