module

public import Incidence.ProductWitnessQuiverControls

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open MvPolynomial Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent

theorem scaledSquare_propagation_zero :
    propagation (scaledSquare 0).program = 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact propagation_zero_of_le _ _ _ le_rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      rw [hj, scaledSquare_arrow]
      simp
  · apply propagation_zero_of_le
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact Fin.zero_le _

/-- At the degenerate coefficient point, this direction is injected locally
at the last stage instead of propagating from the first stage. -/
def lastStageDirection : Direction 1 2 Unit :=
  (Fin.lastCases (inputForm 1 0, 0) 0, 0)

theorem scaledSquare_direct_response_at_zero :
    J (scaledSquare 0) lastStageDirection () = (X 0 : Polynomials 1) ^ 3 := by
  have h := congrFun (readout_transfer (scaledSquare 0) lastStageDirection) ()
  have ht : transfer (scaledSquare 0).program = 1 := by
    rw [transfer, scaledSquare_propagation_zero]
    simp [pathSum, Finset.sum_range_succ]
  have hd : lastStageDirection.2 = 0 := rfl
  rw [Pi.add_apply, ht, Matrix.one_mulVec, scaledSquare_readout, hd, map_zero, Pi.zero_apply, add_zero] at h
  change J (scaledSquare 0) lastStageDirection () =
    injection (firstSquare.push (0 • registerForm 0) (registerForm 0))
      lastStageDirection.1 (Fin.last 1) at h
  rw [injection_last] at h
  have hv : lastStageDirection.1 (Fin.last 1) = (inputForm 1 0, 0) := by
    unfold lastStageDirection
    dsimp only
    rw [Fin.lastCases_last]
  rw [hv, localInjection_apply] at h
  simpa [firstSquare_register, pow_succ, mul_comm] using h

/-- Concrete action of the two vertex idempotents and the single arrow.
The coordinates are the two trivial paths and the length-one path. -/
def twoVertexAction (w e₀ e₁ b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![e₀, 0], ![w * b, e₁]]

theorem twoVertexAction_one (w : ℂ) : twoVertexAction w 1 1 0 = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [twoVertexAction]

/-- The multiplication is composition of the two trivial paths and the
arrow. There is no composable pair of length-one paths. -/
theorem twoVertexAction_mul (w e₀ e₁ b f₀ f₁ c : ℂ) :
    twoVertexAction w e₀ e₁ b * twoVertexAction w f₀ f₁ c =
      twoVertexAction w (e₀ * f₀) (e₁ * f₁) (b * f₀ + e₁ * c) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [twoVertexAction]; ring

theorem twoVertexAction_zero_iff (w e₀ e₁ b : ℂ) :
    twoVertexAction w e₀ e₁ b = 0 ↔ e₀ = 0 ∧ e₁ = 0 ∧ w * b = 0 := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 1) 0⟩
  · rintro ⟨rfl, rfl, h⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [twoVertexAction, h]

theorem scaledSquare_numerical_arrow (a : ℂ) :
    ((propagation (scaledSquare a).program).map (aeval (fun _ : Fin 1 => (1 : ℂ))))
      (Fin.last 1) (Fin.castSucc (0 : Fin 1)) = 2 * a := by
  rw [Matrix.map_apply, scaledSquare_arrow]
  simp

/-- At input one the numerical representation is faithful on the three
path coordinates for nonzero parameter. At zero only the arrow coordinate
can lie in its kernel. -/
theorem scaledSquare_path_kernel_at_one (a e₀ e₁ b : ℂ) :
    twoVertexAction (((propagation (scaledSquare a).program).map
      (aeval (fun _ : Fin 1 => (1 : ℂ)))) (Fin.last 1) (Fin.castSucc (0 : Fin 1)))
      e₀ e₁ b = 0 ↔ e₀ = 0 ∧ e₁ = 0 ∧ (a = 0 ∨ b = 0) := by
  rw [scaledSquare_numerical_arrow, twoVertexAction_zero_iff, mul_eq_zero, mul_eq_zero]
  norm_num

noncomputable def diamondFirstBranch : Program 1 2 :=
  firstSquare.push (registerForm 0) (inputForm 1 0)

noncomputable def diamondSecondBranch : Program 1 3 :=
  diamondFirstBranch.push (registerForm 1) (inputForm 2 0)

/-- Two copies of the same intermediate product feed a difference. -/
noncomputable def diamond : Program 1 4 :=
  diamondSecondBranch.push (registerForm 1 - registerForm 0) (inputForm 3 0)

private theorem diamond_A10 : propagation diamond 1 0 = X 0 := by
  change propagation diamond (Fin.castSucc (Fin.castSucc (Fin.last 1)))
    (Fin.castSucc (Fin.castSucc (Fin.castSucc (0 : Fin 1)))) = _
  unfold diamond diamondSecondBranch diamondFirstBranch
  rw [propagation_castSucc_castSucc, propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

private theorem diamond_A20 : propagation diamond 2 0 = X 0 := by
  change propagation diamond (Fin.castSucc (Fin.last 2))
    (Fin.castSucc (Fin.castSucc (0 : Fin 2))) = _
  unfold diamond diamondSecondBranch
  rw [propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

private theorem diamond_A31 : propagation diamond 3 1 = X 0 := by
  change propagation diamond (Fin.last 3) (Fin.castSucc (1 : Fin 3)) = _
  rw [diamond, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

private theorem diamond_A32 : propagation diamond 3 2 = -X 0 := by
  change propagation diamond (Fin.last 3) (Fin.castSucc (2 : Fin 3)) = _
  rw [diamond, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

/-- Both length-two routes are active, but their signed weights cancel in
the aggregate response from the first product to the fourth. -/
theorem diamond_length_two_cancellation :
    propagation diamond 3 1 * propagation diamond 1 0 ≠ 0 ∧
    propagation diamond 3 2 * propagation diamond 2 0 ≠ 0 ∧
    pathWeight (propagation diamond) 2 3 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diamond_A31, diamond_A10]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  · rw [diamond_A32, diamond_A20]
    exact mul_ne_zero (neg_ne_zero.mpr (X_ne_zero _)) (X_ne_zero _)
  · rw [pathWeight_eq_pow (propagation diamond) (propagation_zero_of_le diamond), pow_two,
      Matrix.mul_apply]
    change (∑ u : Fin 4, propagation diamond 3 u * propagation diamond u 0) = 0
    simp only [Fin.sum_univ_four, propagation_zero_of_le diamond 0 0 le_rfl,
      propagation_zero_of_le diamond 3 3 le_rfl, diamond_A31, diamond_A10, diamond_A32, diamond_A20,
      mul_zero, zero_mul, zero_add, add_zero, neg_mul, add_neg_cancel]

private theorem diamond_A21 : propagation diamond 2 1 = 0 := by
  change propagation diamond (Fin.castSucc (Fin.last 2))
    (Fin.castSucc (Fin.castSucc (1 : Fin 2))) = _
  unfold diamond diamondSecondBranch
  rw [propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot]

private theorem diamond_A30 : propagation diamond 3 0 = 0 := by
  change propagation diamond (Fin.last 3) (Fin.castSucc (0 : Fin 3)) = _
  rw [diamond, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot]

private theorem diamond_sq20 : (propagation diamond ^ 2) 2 0 = 0 := by
  rw [pow_two, Matrix.mul_apply]
  change (∑ i : Fin 4, propagation diamond 2 i * propagation diamond i 0) = 0
  simp only [Fin.sum_univ_four, propagation_zero_of_le diamond 0 0 le_rfl, diamond_A21,
    propagation_zero_of_le diamond 2 2 le_rfl, propagation_zero_of_le diamond 2 3 (by decide),
    zero_mul, mul_zero, add_zero]

theorem diamond_transfer_first_to_last : transfer diamond 3 0 = 0 := by
  have h20 := diamond_sq20
  have h00 := pow_zero_of_gap (propagation diamond) (propagation_zero_of_le diamond) 2 0 0 (by decide)
  have h10 := pow_zero_of_gap (propagation diamond) (propagation_zero_of_le diamond) 2 1 0 (by decide)
  have h3 : (propagation diamond ^ 3) 3 0 = 0 := by
    change (propagation diamond ^ (2 + 1)) 3 0 = 0
    rw [pow_succ', Matrix.mul_apply]
    change (∑ i : Fin 4, propagation diamond 3 i * (propagation diamond ^ 2) i 0) = 0
    simp only [Fin.sum_univ_four, h00, h10, h20, propagation_zero_of_le diamond 3 3 le_rfl,
      zero_mul, mul_zero, add_zero]
  have h2 := diamond_length_two_cancellation.2.2
  rw [pathWeight_eq_pow (propagation diamond) (propagation_zero_of_le diamond)] at h2
  simp only [transfer, pathSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Matrix.add_apply, pow_zero, Matrix.one_apply, pow_one, h2, h3, diamond_A30, add_zero]
  decide

end Incidence.ProductWitnessQuiver
