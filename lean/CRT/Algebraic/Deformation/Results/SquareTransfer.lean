module

public import CRT.Algebraic.Deformation.Quivers.Transfer
public import CRT.Algebraic.Deformation.Results.SquarePrograms

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open MvPolynomial Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent
open scoped BigOperators

private theorem eval_smul (a : ℂ) (f : AffineForm r t) (v : Fin t → Polynomials r) :
    (a • f).eval v = a • f.eval v := by
  simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]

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
