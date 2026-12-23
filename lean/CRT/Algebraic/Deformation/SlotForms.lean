module

public import CRT.Algebraic.Deformation.Tangent

/-!
# Selecting input and product slots

Use `inputForm` and `registerForm` to build factors and readouts without
manual offsets. Register zero is the most recent product.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial TrivSqZeroExt
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped BigOperators

/-- Position of an input after the constant slot. -/
def inputSlot (t : ℕ) (i : Fin r) : Fin (1 + (r + t)) :=
  Fin.natAdd 1 (Fin.castAdd t i)

/-- Position of a register after the constant and input slots. -/
def registerSlot (j : Fin t) : Fin (1 + (r + t)) :=
  Fin.natAdd 1 (Fin.natAdd r j)

/-- Select one input variable. -/
def inputForm (t : ℕ) (i : Fin r) : AffineForm r t := AffineForm.select (inputSlot t i)
/-- Select one reusable product. -/
def registerForm (j : Fin t) : AffineForm r t := AffineForm.select (registerSlot (r := r) j)

/-- An input selector ignores all registers. -/
@[simp] theorem eval_inputForm (i : Fin r) (v : Fin t → Polynomials r) :
    (inputForm t i).eval v = X i := by
  rw [inputForm, AffineForm.eval_select, inputSlot, basis, Fin.addCases_right, Fin.addCases_left]

/-- A register selector returns the chosen polynomial. -/
@[simp] theorem eval_registerForm (j : Fin t) (v : Fin t → Polynomials r) :
    (registerForm (r := r) j).eval v = v j := by
  rw [registerForm, AffineForm.eval_select, registerSlot, basis, Fin.addCases_right, Fin.addCases_right]

@[simp] theorem eval_add_form (f g : AffineForm r t) (v : Fin t → Polynomials r) :
    (f + g).eval v = f.eval v + g.eval v := by
  simp only [AffineForm.eval, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtracting forms subtracts the corresponding polynomial values. -/
@[simp] theorem eval_sub_form (f g : AffineForm r t) (v : Fin t → Polynomials r) :
    (f - g).eval v = f.eval v - g.eval v := by
  simp only [AffineForm.eval, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- A zero form evaluates to zero. -/
@[simp] theorem eval_zero_form (v : Fin t → Polynomials r) : (0 : AffineForm r t).eval v = 0 := by
  simp [AffineForm.eval]

theorem formVariation_select (i : Fin (1 + (r + t))) (df : AffineForm r t)
    (v dv : Fin t → Polynomials r) :
    formVariation (AffineForm.select i) df v dv = df.eval v + tangentBasis dv i := by
  classical
  unfold formVariation AffineForm.select
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

@[simp] theorem formVariation_register (j : Fin t) (df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariation (registerForm (r := r) j) df v dv = df.eval v + dv j := by
  rw [registerForm, formVariation_select, registerSlot, tangentBasis,
    Fin.addCases_right, Fin.addCases_right]

@[simp] theorem formVariation_input (i : Fin r) (df : AffineForm r t) (v dv : Fin t → Polynomials r) :
    formVariation (inputForm t i) df v dv = df.eval v := by
  rw [inputForm, formVariation_select, inputSlot, tangentBasis,
    Fin.addCases_right, Fin.addCases_left, add_zero]

@[simp] theorem formVariation_at_empty (f df : AffineForm r 0) :
    formVariation f df (Program.empty : Program r 0).registers
      (fun i => (i : Fin 0).elim0) = df.eval Program.empty.registers := by
  rw [formVariation]
  have h (i : Fin (1 + (r + 0))) :
      tangentBasis (r := r) (fun j : Fin 0 => j.elim0) i = 0 := by
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun j => j.elim0)) i
    · rw [tangentBasis, Fin.addCases_left]
    · rw [tangentBasis, Fin.addCases_right, Fin.addCases_left]
  simp [h]

theorem firstRegisterDerivative (l h : AffineForm r 0) (d : StageForms r 1 ℂ) :
    registerDerivative (Program.empty.push l h) d 0 =
      AffineForm.eval (d 0).1 Program.empty.registers * h.eval Program.empty.registers +
      AffineForm.eval (d 0).2 Program.empty.registers * l.eval Program.empty.registers := by
  rw [registerDerivative_push, Fin.cons_zero]
  have he : registerDerivative (Program.empty : Program r 0) d.prefix =
      fun i : Fin 0 => i.elim0 := by funext i; exact i.elim0
  rw [he, formVariation_at_empty, formVariation_at_empty]
  rfl

def stageDirection (l h : AffineForm r 0) : StageForms r 1 ℂ :=
  Fin.lastCases (l, h) (fun i => i.elim0)

@[simp] theorem stageDirection_zero (l h : AffineForm r 0) :
    stageDirection l h 0 = (l, h) :=
  Fin.lastCases_last ..

end Incidence.ProductWitnessTangent
