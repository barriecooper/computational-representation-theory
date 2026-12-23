module

public import CRT.Algebraic.Observation.ThreeCharacters
public import CRT.Algebraic.Deformation.SlotForms

/-!
# Two cubics in one marked product program

The only moving slots are in the final affine form. `reading` computes
the original coefficient differential at a point, allowing a third
constant direction for the orbit selection experiment.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open ProductWitnessTangent MELMultivariateArithmetic MELMultivariateFiltration
  ProjectiveProductPrograms MvPolynomial

/-- Alternating cubic on the plane. -/
def D (v : Plane) := (v 0-v 1)*(v 1-(-v 0-v 1))*((-v 0-v 1)-v 0)

/-- Symmetric cubic on the plane. -/
def P (v : Plane) := v 0*v 1*(-v 0-v 1)

/-- Four chronological products compute the two cubics. The final
registers in newest-first order are P, xy, D and (x-y)(y-z). -/
def program : Program 2 4 :=
  let x (n : ℕ) := inputForm (r := 2) n 0
  let y (n : ℕ) := inputForm (r := 2) n 1
  let z (n : ℕ) := 0 - x n - y n
  let p := Program.empty.push (x 0-y 0) (y 0-z 0)
  let q := p.push (registerForm 0) (z 1-x 1)
  (q.push (x 2) (y 2)).push (registerForm 0) (z 3)

/-- A fixed witness with the symmetric register as baseline readout. -/
def marked : TupleProgram 2 4 Unit := ⟨program,fun _ => registerForm 0⟩

/-- The constant position precedes the inputs and product positions. -/
def offset : AffineForm 2 4 := AffineForm.select (Fin.castAdd 6 (0 : Fin 1))

/-- Vary only the constant, D and P in the marked readout. -/
def slots : ℂ × ℂ × ℂ →ₗ[ℂ] Direction 2 4 Unit where
  toFun u := (0,fun _ => u.1 • offset + u.2.1 • registerForm 2 + u.2.2 • registerForm 0)
  map_add' u v := by
    apply Prod.ext
    · simp
    · funext i; simp [add_smul]; abel
  map_smul' d u := by
    apply Prod.ext
    · simp
    · funext i; simp [smul_add,mul_smul]

/-- The polynomial differential before selecting observations. -/
def polynomial : ℂ × ℂ × ℂ →ₗ[ℂ] Polynomials 2 :=
  (LinearMap.proj ()).comp ((J marked).comp slots)

private theorem scale (z : ℂ) (f : AffineForm 2 4) (v : Fin 4 → Polynomials 2) :
    (z • f).eval v = z • f.eval v := by
  simp [AffineForm.eval,Finset.smul_sum,mul_smul]

/-- The restricted J actually reads these three allowed slots. -/
theorem polynomial_eq (u : ℂ × ℂ × ℂ) :
    polynomial u = u.1 • (1 : Polynomials 2) + u.2.1 • program.registers 2 +
      u.2.2 • program.registers 0 := by
  change J marked (slots u) () = _
  rw [J_apply]
  change formVariation (registerForm 0)
    (u.1 • offset + u.2.1 • registerForm 2 + u.2.2 • registerForm 0)
    program.registers (registerDerivative program 0) = _
  rw [map_zero,formVariation_register,Pi.zero_apply,add_zero,eval_add_form,eval_add_form,
    scale,scale,scale,eval_registerForm,eval_registerForm,offset,AffineForm.eval_select,
    MELMultivariateArithmetic.basis,Fin.addCases_left]

/-- A permitted point probe on the actual polynomial differential. -/
def readAt (v : Plane) : ℂ × ℂ × ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval v).toLinearMap.comp polynomial

/-- Evaluation includes the dependent third coordinate z = -x-y. -/
theorem reading (v : Plane) (u : ℂ × ℂ × ℂ) :
    readAt v u = u.1 + u.2.1 * D v + u.2.2 * P v := by
  change MvPolynomial.aeval v (polynomial u) = _
  rw [polynomial_eq]
  have hD : program.registers 2 =
      (X 0-X 1)*(X 1-(0-X 0-X 1))*((0-X 0-X 1)-X 0) := by
    change program.registers (Fin.succ (Fin.succ 0)) = _
    simp only [program,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_sub_form,eval_zero_form,eval_inputForm]
  have hP : program.registers 0 = X 0*X 1*(0-X 0-X 1) := by
    simp only [program,Program.registers,Fin.cons_zero,eval_registerForm,
      eval_sub_form,eval_zero_form,eval_inputForm]
  rw [hD,hP]
  simp [D,P]

end Incidence.Three
