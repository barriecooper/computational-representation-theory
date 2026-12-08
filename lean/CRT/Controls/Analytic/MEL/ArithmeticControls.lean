module

public import CRT.Analytic.MEL.ArithmeticExtraction

@[expose] public section

namespace Incidence.MELArithmetic

open Complex Polynomial MELFiltration

theorem opposite_exponents : Augments (fun z : ℂ => exp z * exp (-z)) 1 := by
  have h₁ := Augments.exp (g := id) differentiable_id
  have h₂ := Augments.exp (g := -id) differentiable_id.neg
  change Augments (fun z => exp z * exp (-z)) 1
  simpa [Function.comp_def, Pi.mul_def, Pi.neg_def] using h₁.mul h₂

theorem exponential_shift (c : ℂ) :
    Augments (fun z : ℂ => exp (z + c)) (C (exp c)) := by
  have h := Augments.exp (g := fun z => z + c) (differentiable_id.add_const c)
  simpa [Function.comp_def] using h

theorem log_product_branch (c : ℂ) (hc : exp c = 1) :
    (∀ z : ℂ, exp (z ^ 2 + z + c) = exp (z ^ 2) * exp z) ∧
    Augments (fun z : ℂ => z ^ 2 + z + c) (X ^ 2 + X + C c) := by
  refine ⟨fun z => by simp [exp_add, hc], ?_⟩
  have he : (fun z : ℂ => (X ^ 2 + X + C c).eval z) = fun z => z ^ 2 + z + c := by
    funext z
    simp
  rw [← he]
  exact Augments.polynomial _

noncomputable def square : Program 1 := Program.empty.push (.select 1) (.select 1)

noncomputable def squareTwice : Program 2 := square.push (.select 2) (.select 2)

theorem squareTwice_output : squareTwice.output (.select 2) = X ^ 4 := by
  simp only [Program.output, AffineForm.eval_select, squareTwice, square, Program.registers]
  change (X * X) * (X * X) = (X : ℂ[X]) ^ 4
  ring

theorem zero_wire : Augments (fun _ => 0) 0 := by
  simpa only [eval_zero] using Augments.polynomial 0

theorem scalar_wire (c : ℂ) : Augments (fun _ => c) (C c) := by
  simpa only [eval_C] using Augments.polynomial (C c)

theorem input_wire : Augments (fun z => z) X := by
  simpa only [eval_X] using Augments.polynomial X

/-- The first square feeds both later instructions, and remains one register. -/
noncomputable def sharedProducts : Program 3 := squareTwice.push (.select 3) (.select 1)

theorem sharedProducts_output :
    sharedProducts.output (fun i => if i = 2 ∨ i = 3 then 1 else 0) = X ^ 3 + X ^ 4 := by
  norm_num [Program.output, AffineForm.eval, Fin.sum_univ_succ, basis]
  simp only [sharedProducts, squareTwice, square, Program.registers, AffineForm.eval_select]
  change (X * X) * X + (X * X) * (X * X) = (X : ℂ[X]) ^ 3 + X ^ 4
  ring

end Incidence.MELArithmetic
