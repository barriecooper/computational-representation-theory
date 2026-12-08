module

public import Incidence.Algebraic.Deformation.Results.SquareTransfer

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

/-- Two copies of the same intermediate product feed a weighted difference. -/
noncomputable def diamondFamily (a : ℂ) : Program 1 4 :=
  diamondSecondBranch.push (registerForm 1 - a • registerForm 0) (inputForm 3 0)

/-- The weight-one member retains exactly the earlier marked program. -/
noncomputable def diamond : Program 1 4 :=
  diamondSecondBranch.push (registerForm 1 - registerForm 0) (inputForm 3 0)

theorem diamondFamily_one : diamondFamily 1 = diamond := by
  simp [diamondFamily, diamond]

theorem diamondFamily_A10 (a : ℂ) : propagation (diamondFamily a) 1 0 = X 0 := by
  change propagation (diamondFamily a) (Fin.castSucc (Fin.castSucc (Fin.last 1)))
    (Fin.castSucc (Fin.castSucc (Fin.castSucc (0 : Fin 1)))) = _
  unfold diamondFamily diamondSecondBranch diamondFirstBranch
  rw [propagation_castSucc_castSucc, propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

theorem diamondFamily_A20 (a : ℂ) : propagation (diamondFamily a) 2 0 = X 0 := by
  change propagation (diamondFamily a) (Fin.castSucc (Fin.last 2))
    (Fin.castSucc (Fin.castSucc (0 : Fin 2))) = _
  unfold diamondFamily diamondSecondBranch
  rw [propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

theorem diamondFamily_A31 (a : ℂ) : propagation (diamondFamily a) 3 1 = X 0 := by
  change propagation (diamondFamily a) (Fin.last 3) (Fin.castSucc (1 : Fin 3)) = _
  rw [diamondFamily, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

theorem diamondFamily_A32 (a : ℂ) : propagation (diamondFamily a) 3 2 = -C a * X 0 := by
  change propagation (diamondFamily a) (Fin.last 3) (Fin.castSucc (2 : Fin 3)) = _
  rw [diamondFamily, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot, basis, Fin.addCases]

theorem diamondFamily_A21 (a : ℂ) : propagation (diamondFamily a) 2 1 = 0 := by
  change propagation (diamondFamily a) (Fin.castSucc (Fin.last 2))
    (Fin.castSucc (Fin.castSucc (1 : Fin 2))) = _
  unfold diamondFamily diamondSecondBranch
  rw [propagation_castSucc_castSucc, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot]

theorem diamondFamily_A30 (a : ℂ) : propagation (diamondFamily a) 3 0 = 0 := by
  change propagation (diamondFamily a) (Fin.last 3) (Fin.castSucc (0 : Fin 3)) = _
  rw [diamondFamily, propagation_last_castSucc]
  simp [arrowWeight, registerForm, inputForm, AffineForm.select, registerSlot, inputSlot]

theorem diamondFamily_path_products (a : ℂ) :
    propagation (diamondFamily a) 3 1 * propagation (diamondFamily a) 1 0 = X 0 ^ 2 ∧
    propagation (diamondFamily a) 3 2 * propagation (diamondFamily a) 2 0 = -C a * X 0 ^ 2 := by
  rw [diamondFamily_A31, diamondFamily_A10, diamondFamily_A32, diamondFamily_A20, pow_two, mul_assoc]
  exact ⟨rfl, rfl⟩

theorem diamondFamily_length_two (a : ℂ) :
    pathWeight (propagation (diamondFamily a)) 2 3 0 = (1 - C a) * X 0 ^ 2 := by
  rw [pathWeight_eq_pow _ (propagation_zero_of_le _), pow_two, Matrix.mul_apply]
  let p := diamondFamily a
  change (∑ u : Fin 4, propagation p 3 u * propagation p u 0) = _
  simp only [Fin.sum_univ_four, propagation_zero_of_le p 0 0 le_rfl,
    propagation_zero_of_le p 3 3 le_rfl, mul_zero, zero_mul, zero_add, add_zero]
  rw [(diamondFamily_path_products a).1, (diamondFamily_path_products a).2]
  ring

private theorem diamondFamily_sq20 (a : ℂ) : (propagation (diamondFamily a) ^ 2) 2 0 = 0 := by
  rw [pow_two, Matrix.mul_apply]
  let p := diamondFamily a
  change (∑ i : Fin 4, propagation p 2 i * propagation p i 0) = 0
  have h21 : propagation p 2 1 = 0 := diamondFamily_A21 a
  simp only [Fin.sum_univ_four, propagation_zero_of_le p 0 0 le_rfl, h21,
    propagation_zero_of_le p 2 2 le_rfl, propagation_zero_of_le p 2 3 (by decide),
    zero_mul, mul_zero, add_zero]

theorem diamondFamily_transfer_first_to_last (a : ℂ) :
    transfer (diamondFamily a) 3 0 = (1 - C a) * X 0 ^ 2 := by
  let p := diamondFamily a
  have h20 : (propagation p ^ 2) 2 0 = 0 := diamondFamily_sq20 a
  have h00 := pow_zero_of_gap (propagation p) (propagation_zero_of_le p) 2 0 0 (by decide)
  have h10 := pow_zero_of_gap (propagation p) (propagation_zero_of_le p) 2 1 0 (by decide)
  have h3 : (propagation p ^ 3) 3 0 = 0 := by
    change (propagation p ^ (2 + 1)) 3 0 = 0
    rw [pow_succ', Matrix.mul_apply]
    change (∑ i : Fin 4, propagation p 3 i * (propagation p ^ 2) i 0) = 0
    simp only [Fin.sum_univ_four, h00, h10, h20, propagation_zero_of_le p 3 3 le_rfl,
      zero_mul, mul_zero, add_zero]
  have h2 : (propagation p ^ 2) 3 0 = (1 - C a) * X 0 ^ 2 := by
    rw [← pathWeight_eq_pow _ (propagation_zero_of_le _)]
    exact diamondFamily_length_two a
  change transfer p 3 0 = _
  have h30 : propagation p 3 0 = 0 := diamondFamily_A30 a
  simp only [transfer, pathSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Matrix.add_apply, pow_zero, Matrix.one_apply, pow_one, h2, h3, h30, add_zero, zero_add]
  rw [ite_eq_right (show (3 : Fin 4) ≠ 0 by decide), zero_add]

/-- Both length-two routes are active, but their signed weights cancel in
the aggregate response from the first product to the fourth. -/
theorem diamond_length_two_cancellation :
    propagation diamond 3 1 * propagation diamond 1 0 ≠ 0 ∧
    propagation diamond 3 2 * propagation diamond 2 0 ≠ 0 ∧
    pathWeight (propagation diamond) 2 3 0 = 0 := by
  rw [← diamondFamily_one, (diamondFamily_path_products 1).1, (diamondFamily_path_products 1).2,
    diamondFamily_length_two]
  simp [X_ne_zero]

theorem diamond_transfer_first_to_last : transfer diamond 3 0 = 0 := by
  rw [← diamondFamily_one, diamondFamily_transfer_first_to_last]
  simp

end Incidence.ProductWitnessQuiver
