module

public import Incidence.ProductWitnessReplay
public import Incidence.ProductWitnessQuiverControls

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessQuiver

noncomputable def squareTarget : TupleProgram 1 1 Unit :=
  ⟨firstSquare, fun _ => registerForm 0⟩

noncomputable def suppliedSquare : Fin 1 → AffineForm 1 1 := fun _ => registerForm 0

theorem replaySquare_substitution :
    replaySubstitution firstSquare suppliedSquare (X 0) = (X 0 : Polynomials 1) ^ 2 := by
  rw [replaySubstitution, aeval_X]
  change firstSquare.output (registerForm 0) = _
  rw [Program.output, eval_registerForm, firstSquare_register]

theorem replaySquare_output :
    (replayTuple firstSquare suppliedSquare squareTarget).output () =
      (X 0 : Polynomials 1) ^ 4 := by
  rw [replay_output]
  change replaySubstitution firstSquare suppliedSquare (firstSquare.output (registerForm 0)) = _
  rw [Program.output, eval_registerForm, firstSquare_register, map_pow, replaySquare_substitution]
  ring

def inputReadoutDirection : Direction 1 t Unit := (0, fun _ => inputForm t 0)

theorem J_readout_only (p : TupleProgram r t ι) (d : ι → AffineForm r t) (i : ι) :
    J p (0, d) i = (d i).eval p.program.registers := by
  rw [J_apply]
  change formVariation (p.readout i) (d i) p.program.registers (registerDerivative p.program 0) = _
  rw [map_zero]
  simp [formVariation, tangentBasis, Fin.sum_univ_add]

theorem inputReadout_J (p : TupleProgram 1 t Unit) :
    J p inputReadoutDirection () = X 0 := by
  rw [inputReadoutDirection, J_readout_only]
  exact eval_inputForm _ _

theorem replaySquare_direction :
    J (replayTuple firstSquare suppliedSquare squareTarget)
      (replayDirection suppliedSquare inputReadoutDirection) () = (X 0 : Polynomials 1) ^ 2 := by
  rw [replay_J, inputReadout_J, replaySquare_substitution]

theorem replayZero_kills_direction :
    J squareTarget inputReadoutDirection () ≠ 0 ∧
      J (replayTuple firstSquare (0 : Fin 1 → AffineForm 1 1) squareTarget)
        (replayDirection 0 inputReadoutDirection) () = 0 := by
  rw [inputReadout_J, replay_J, inputReadout_J]
  refine ⟨X_ne_zero _, ?_⟩
  rw [replaySubstitution, aeval_X]
  change firstSquare.output 0 = 0
  simp [Program.output, AffineForm.eval]

noncomputable def identityTarget : TupleProgram 1 0 Unit :=
  ⟨Program.empty, fun _ => inputForm 0 0⟩

theorem replayIdentity_square :
    replayTuple firstSquare suppliedSquare identityTarget = squareTarget := by
  have h : prefixPullForm suppliedSquare (inputForm 0 (0 : Fin 1)) =
      (registerForm (r := 1) (0 : Fin 1)) := by
    have hconstant : inputForm 0 (0 : Fin 1) (constantSlot 1 0) = 0 := by
      simp [inputForm, AffineForm.select, constantSlot, inputSlot]
    have hinput : inputForm 0 (0 : Fin 1) (inputSlot 0 0) = 1 := by
      simp [inputForm, AffineForm.select]
    change prefixPullForm suppliedSquare (inputForm 0 (0 : Fin 1)) = suppliedSquare 0
    funext j
    refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) j
    · rw [Fin.eq_zero i]
      change prefixPullForm suppliedSquare (inputForm 0 (0 : Fin 1)) (constantSlot 1 1) =
        suppliedSquare 0 (constantSlot 1 1)
      simp only [prefixPullForm, constantSlot, Fin.addCases_left, Fin.sum_univ_one]
      exact congrArg (fun x : ℂ => x + inputForm 0 (0 : Fin 1) (inputSlot 0 0) *
        suppliedSquare 0 (constantSlot 1 1)) hconstant |>.trans
          (by simp [hinput, constantSlot])
    · change prefixPullForm suppliedSquare (inputForm 0 (0 : Fin 1)) (inputSlot 1 i) =
        suppliedSquare 0 (inputSlot 1 i)
      have he : inputForm 0 (0 : Fin 1) 1 = 1 := hinput
      simp [prefixPullForm, inputSlot, he]
    · change prefixPullForm suppliedSquare (inputForm 0 (0 : Fin 1)) (registerSlot i) =
        suppliedSquare 0 (registerSlot i)
      simp only [prefixPullForm, registerSlot, Fin.addCases_right, joinRegisters, Fin.sum_univ_one,
        hinput, one_mul]
  exact congrArg (fun f : AffineForm 1 1 => (⟨firstSquare, fun _ => f⟩ : TupleProgram 1 1 Unit)) h

def squarePrefixDirection : Direction 1 1 Unit :=
  (stageDirection (AffineForm.select 0) 0, 0)

theorem varying_square_prefix :
    J (replayTuple firstSquare suppliedSquare identityTarget) squarePrefixDirection () = X 0 := by
  rw [replayIdentity_square, J_apply]
  change formVariation (registerForm 0) 0 firstSquare.registers
    (registerDerivative firstSquare (stageDirection (AffineForm.select 0) 0)) = _
  rw [formVariation_register]
  change (0 : AffineForm 1 1).eval firstSquare.registers +
    registerDerivative (Program.empty.push (inputForm 0 0) (inputForm 0 0))
      (stageDirection (AffineForm.select 0) 0) 0 = _
  rw [firstRegisterDerivative, stageDirection_zero]
  simp [AffineForm.eval_select, basis, Fin.addCases]

/-- For the same replay, freezing the prefix restricts the readout responses
to the span of the constant and the supplied square. -/
theorem frozen_square_prefix_excludes_linear (d : Direction 1 0 Unit) :
    J (replayTuple firstSquare suppliedSquare identityTarget)
        (replayDirection suppliedSquare d) () ≠ X 0 := by
  rw [replay_J]
  have hd : d = (0, d.2) := Prod.ext (funext fun i => i.elim0) rfl
  have hJ : J identityTarget d () =
      C (d.2 () 0) + C (d.2 () 1) * X 0 := by
    conv_lhs => rw [hd, J_readout_only]
    change (d.2 ()).eval (Program.empty : Program 1 0).registers = _
    rw [← evaluateForm_baseline, evaluateForm_slots]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hJ, map_add, map_mul, replaySquare_substitution]
  simp only [replaySubstitution, aeval_C]
  intro h
  change C (d.2 () 0) + C (d.2 () 1) * X 0 ^ 2 = X 0 at h
  have hcoeff := congrArg (fun p : Polynomials 1 => p.coeff (Finsupp.single (0 : Fin 1) 1)) h
  rw [AddMonoidAlgebra.coeff_add] at hcoeff
  change (C (d.2 () 0) : Polynomials 1).coeff (Finsupp.single 0 1) +
    (C (d.2 () 1) * (X 0 : Polynomials 1) ^ 2).coeff (Finsupp.single 0 1) =
      (X (0 : Fin 1) : Polynomials 1).coeff (Finsupp.single 0 1) at hcoeff
  rw [coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at hcoeff
  have hn : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro hz
    have ht := congrFun (congrArg DFunLike.coe hz) 0
    simp at ht
  simp [hn] at hcoeff

end Incidence.ProductWitnessTangent
