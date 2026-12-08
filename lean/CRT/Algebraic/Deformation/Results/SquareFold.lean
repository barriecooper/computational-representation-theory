module

public import CRT.Algebraic.Deformation.Quivers.Intertwiner
public import CRT.Algebraic.Deformation.Results.SquareTransfer

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open Matrix MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent

noncomputable def sharedSquare : TupleProgram 1 2 Unit :=
  ⟨firstSquare.push (registerForm 0) (registerForm 0), fun _ => registerForm 0⟩

noncomputable def copiedSquarePrefix : Program 1 2 :=
  firstSquare.push (inputForm 1 0) (inputForm 1 0)

noncomputable def copiedSquare : TupleProgram 1 3 Unit :=
  ⟨copiedSquarePrefix.push (registerForm 0) (registerForm 1), fun _ => registerForm 0⟩

theorem copiedSquarePrefix_registers :
    copiedSquarePrefix.registers = ![(X 0 : Polynomials 1) ^ 2, X 0 ^ 2] := by
  funext i
  fin_cases i
  · simp [copiedSquarePrefix, Program.registers, pow_two]
  · exact firstSquare_register

theorem sharedSquare_output :
    sharedSquare.output () = (X 0 : Polynomials 1) ^ 4 := by
  change (firstSquare.push (registerForm 0) (registerForm 0)).output (registerForm 0) = _
  rw [Program.output, eval_registerForm]
  change (registerForm 0).eval firstSquare.registers * (registerForm 0).eval firstSquare.registers = _
  rw [eval_registerForm, firstSquare_register]
  ring

theorem copiedSquare_output :
    copiedSquare.output () = (X 0 : Polynomials 1) ^ 4 := by
  change (copiedSquarePrefix.push (registerForm 0) (registerForm 1)).output (registerForm 0) = _
  rw [Program.output, eval_registerForm]
  change (registerForm 0).eval copiedSquarePrefix.registers *
    (registerForm 1).eval copiedSquarePrefix.registers = _
  rw [eval_registerForm, eval_registerForm, copiedSquarePrefix_registers]
  simp
  ring

noncomputable def squareDuplication : Matrix (Fin 3) (Fin 2) (Polynomials 1) :=
  Matrix.of ![![1, 0], ![1, 0], ![0, 1]]

theorem squareDuplication_apply (v : Fin 2 → Polynomials 1) :
    squareDuplication *ᵥ v = ![v 0, v 0, v 1] := by
  funext i
  fin_cases i <;> simp [squareDuplication, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sharedSquare_propagation :
    propagation sharedSquare.program =
      Matrix.of ![![0, 0], ![2 * (X 0 : Polynomials 1) ^ 2, 0]] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact propagation_zero_of_le _ _ _ (by decide)
  · exact propagation_zero_of_le _ _ _ (by decide)
  · have h : sharedSquare.program = (scaledSquare 1).program := by
      simp [sharedSquare, scaledSquare]
    rw [h]
    have h₂ := scaledSquare_arrow (1 : ℂ)
    rw [mul_one, map_ofNat] at h₂
    exact h₂
  · exact propagation_zero_of_le _ _ _ (by decide)

theorem copiedSquare_propagation :
    propagation copiedSquare.program =
      Matrix.of ![![0, 0, 0], ![0, 0, 0],
        ![(X 0 : Polynomials 1) ^ 2, X 0 ^ 2, 0]] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact propagation_zero_of_le _ _ _ (by decide)
  · exact propagation_zero_of_le _ _ _ (by decide)
  · exact propagation_zero_of_le _ _ _ (by decide)
  · change propagation (copiedSquarePrefix.push (registerForm 0) (registerForm 1))
      (Fin.castSucc (Fin.last 1)) (Fin.castSucc (Fin.castSucc 0)) = 0
    rw [propagation_castSucc_castSucc]
    change propagation (firstSquare.push (inputForm 1 0) (inputForm 1 0)) (Fin.last 1)
      (Fin.castSucc 0) = 0
    rw [propagation_last_castSucc]
    simp [arrowWeight, inputForm, AffineForm.select, inputSlot, registerSlot]
  · exact propagation_zero_of_le _ _ _ (by decide)
  · exact propagation_zero_of_le _ _ _ (by decide)
  · change propagation (copiedSquarePrefix.push (registerForm 0) (registerForm 1))
      (Fin.last 2) (Fin.castSucc 0) = _
    rw [propagation_last_castSucc, arrowWeight, eval_registerForm, eval_registerForm,
      copiedSquarePrefix_registers]
    simp [registerForm, AffineForm.select, registerSlot, Fin.rev]
  · change propagation (copiedSquarePrefix.push (registerForm 0) (registerForm 1))
      (Fin.last 2) (Fin.castSucc 1) = _
    rw [propagation_last_castSucc, arrowWeight, eval_registerForm, eval_registerForm,
      copiedSquarePrefix_registers]
    simp [registerForm, AffineForm.select, registerSlot, Fin.rev]
  · exact propagation_zero_of_le _ _ _ (by decide)

theorem squareFold_propagation :
    propagation copiedSquare.program * squareDuplication =
      squareDuplication * propagation sharedSquare.program := by
  rw [copiedSquare_propagation, sharedSquare_propagation]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [squareDuplication, two_mul]

theorem squareFold_transfer :
    transfer copiedSquare.program * squareDuplication =
      squareDuplication * transfer sharedSquare.program :=
  transfer_intertwines _ _ _ squareFold_propagation

theorem squareFold_readout :
    readoutPropagation copiedSquare * squareDuplication = readoutPropagation sharedSquare := by
  apply Matrix.ext
  intro i j
  cases i
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [readoutPropagation, copiedSquare, sharedSquare, squareDuplication,
    registerForm, registerSlot, AffineForm.select, Fin.rev]

/-- Average the two copies and keep the final state. -/
noncomputable def squareAverage (v : Fin 3 → Polynomials 1) : Fin 2 → Polynomials 1 :=
  ![C (1 / 2 : ℂ) * (v 0 + v 1), v 2]

/-- The independent anti-diagonal state of the two copies. -/
noncomputable def squareDifference (b : Polynomials 1) : Fin 3 → Polynomials 1 :=
  ![b, -b, 0]

theorem squareAverage_duplication (v : Fin 2 → Polynomials 1) :
    squareAverage (squareDuplication *ᵥ v) = v := by
  rw [squareDuplication_apply]
  funext i
  fin_cases i
  · change C (1 / 2 : ℂ) * (v 0 + v 0) = v 0
    rw [← two_mul, ← mul_assoc, show C (1 / 2 : ℂ) * 2 = (1 : Polynomials 1) by
      rw [← map_ofNat C 2, ← map_mul]; norm_num, one_mul]
  · rfl

private theorem half_polynomial : (C (1 / 2 : ℂ) : Polynomials 1) +
    C (1 / 2 : ℂ) = 1 := by
  rw [← map_add]
  norm_num

theorem square_state_decomposition (v : Fin 3 → Polynomials 1) :
    v = squareDuplication *ᵥ squareAverage v + squareDifference (C (1 / 2 : ℂ) * (v 0 - v 1)) := by
  rw [squareDuplication_apply]
  funext i
  fin_cases i
  · change v 0 = C (1 / 2 : ℂ) * (v 0 + v 1) + C (1 / 2 : ℂ) * (v 0 - v 1)
    rw [show C (1 / 2 : ℂ) * (v 0 + v 1) + C (1 / 2 : ℂ) * (v 0 - v 1) =
      (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * v 0 by ring, half_polynomial, one_mul]
  · change v 1 = C (1 / 2 : ℂ) * (v 0 + v 1) + -(C (1 / 2 : ℂ) * (v 0 - v 1))
    rw [show C (1 / 2 : ℂ) * (v 0 + v 1) + -(C (1 / 2 : ℂ) * (v 0 - v 1)) =
      (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * v 1 by ring, half_polynomial, one_mul]
  · change v 2 = v 2 + 0
    rw [add_zero]

theorem squareDifference_output_blind (b : Polynomials 1) :
    propagation copiedSquare.program *ᵥ squareDifference b = 0 ∧
      readoutPropagation copiedSquare *ᵥ squareDifference b = 0 := by
  constructor
  · rw [copiedSquare_propagation]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, squareDifference]
  · funext i
    cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, readoutPropagation,
      copiedSquare, registerForm, AffineForm.select, Fin.rev, registerSlot, squareDifference]

theorem squareDifference_transfer (b : Polynomials 1) :
    transfer copiedSquare.program *ᵥ squareDifference b = squareDifference b := by
  symm
  apply (state_solution_iff copiedSquare.program _ _).mp
  rw [(squareDifference_output_blind b).1, zero_add]

theorem squareAverage_difference (b : Polynomials 1) :
    squareAverage (squareDifference b) = 0 := by
  funext i
  fin_cases i
  · change C (1 / 2 : ℂ) * (b + -b) = 0
    rw [add_neg_cancel, mul_zero]
  · rfl

end Incidence.ProductWitnessQuiver
