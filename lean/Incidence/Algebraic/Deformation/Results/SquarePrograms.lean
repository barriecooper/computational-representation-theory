module

public import Incidence.Algebraic.Deformation.SlotForms

@[expose] public section

namespace Incidence.ProductWitnessQuiver

open MvPolynomial Matrix
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms ProductWitnessTangent
open scoped BigOperators

noncomputable def firstSquare : Program 1 1 :=
  Program.empty.push (inputForm 0 0) (inputForm 0 0)

/-- The latest gate uses the earlier register at both operand forms, with
a scalar multiplier on its left occurrence. -/
noncomputable def scaledSquare (a : ℂ) : TupleProgram 1 2 Unit :=
  ⟨firstSquare.push (a • registerForm 0) (registerForm 0), fun _ => registerForm 0⟩

theorem firstSquare_register : firstSquare.registers 0 = (X 0 : Polynomials 1) ^ 2 := by
  simp [firstSquare, Program.registers, pow_two]

end Incidence.ProductWitnessQuiver
