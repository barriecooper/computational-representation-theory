module

public import CRT.Algebraic.Deformation.Quivers.Transfer
public import CRT.Algebraic.Deformation.Results.MinimalRanks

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

end Incidence.ProductWitnessQuiver
