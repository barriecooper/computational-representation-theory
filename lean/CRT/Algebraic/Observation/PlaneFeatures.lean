module

public import CRT.Algebraic.Observation.OrbitProbe
public import CRT.Algebraic.Observation.SeedStack

/-!
# Three standard copies in the marked readout differential

The chronological program stores three squares and two cubic products.
Only the final readout varies. All pairings are bilinear over the complex
numbers, including on isotropic inputs.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open ProductWitnessTangent MELMultivariateArithmetic MELMultivariateFiltration
  ProjectiveProductPrograms MvPolynomial

/-- Independent plane coefficients of the three features. -/
abbrev Coeff := Plane × Plane × Plane

/-- Symmetric quadratic, without conjugation. -/
def Q (v : Plane) := v 0^2 + v 1^2 + (-v 0-v 1)^2

/-- Centred square in the first two coordinates. -/
def W (v : Plane) : Plane := fun i => v i^2 - Q v / 3

/-- Restriction of the three-coordinate dot product. -/
def dot (u v : Plane) := u 0*v 0 + u 1*v 1 + (-u 0-u 1)*(-v 0-v 1)

/-- Testing against the two coordinate vectors suffices. -/
theorem nondegenerate (u : Plane) (h : ∀ v, dot u v = 0) : u = 0 := by
  have x := h ![1,0]
  have y := h ![0,1]
  norm_num [dot] at x y
  funext i; fin_cases i <;> simp
  · linear_combination (2*x-y)/3
  · linear_combination (2*y-x)/3

/-- Five products, newest first at the end: Qy, Qx, z², y², x². -/
def circuit : Program 2 5 :=
  let x (n : ℕ) := inputForm (r := 2) n 0
  let y (n : ℕ) := inputForm (r := 2) n 1
  let z := 0 - x 2 - y 2
  let p := ((Program.empty.push (x 0) (x 0)).push (y 1) (y 1)).push z z
  let q := p.push (registerForm (Fin.succ (Fin.succ (0))) + registerForm (Fin.succ (0)) + registerForm 0) (x 3)
  q.push (registerForm (Fin.succ (Fin.succ (Fin.succ (0)))) + registerForm (Fin.succ (Fin.succ (0))) + registerForm (Fin.succ (0))) (y 4)

/-- Fixed witness, with the newest product as baseline output. -/
def witness : TupleProgram 2 5 Unit := ⟨circuit,fun _ => registerForm 0⟩

/-- Six directions in the final affine form, keeping every product fixed. -/
def slice : Coeff →ₗ[ℂ] Direction 2 5 Unit where
  toFun u := (0,fun _ =>
    u.1 0 • (inputForm 5 0 + inputForm 5 0 + inputForm 5 1) +
    u.1 1 • (inputForm 5 1 + inputForm 5 1 + inputForm 5 0) +
    u.2.1 0 • (registerForm 4 - registerForm 2) +
    u.2.1 1 • (registerForm 3 - registerForm 2) +
    u.2.2 0 • (registerForm 1 + registerForm 1 + registerForm 0) +
    u.2.2 1 • (registerForm 0 + registerForm 0 + registerForm 1))
  map_add' u v := by
    apply Prod.ext
    · simp
    · funext i; simp [add_smul]; abel
  map_smul' d u := by
    apply Prod.ext
    · simp
    · funext i; simp [smul_add,mul_smul]

/-- The restricted differential evaluated at a permitted point. -/
def probe (v : Plane) : Coeff →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval v).toLinearMap.comp ((LinearMap.proj ()).comp ((J witness).comp slice))

private theorem scale (z : ℂ) (f : AffineForm 2 5) (v : Fin 5 → Polynomials 2) :
    (z • f).eval v = z • f.eval v := by
  simp [AffineForm.eval,Finset.smul_sum,mul_smul]

/-- Compute the actual five registers before expanding their readout. -/
theorem registers (v : Plane) (i : Fin 5) :
    MvPolynomial.aeval v (circuit.registers i) =
      ![Q v*v 1,Q v*v 0,(-v 0-v 1)^2,v 1^2,v 0^2] i := by
  fin_cases i
  · change MvPolynomial.aeval v (circuit.registers (0)) = _
    simp only [circuit,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_add_form,eval_sub_form,eval_zero_form,eval_inputForm]
    simp [Q]; ring_nf; simp
  · change MvPolynomial.aeval v (circuit.registers (Fin.succ (0))) = _
    simp only [circuit,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_add_form,eval_sub_form,eval_zero_form,eval_inputForm]
    simp [Q]; ring_nf; simp
  · change MvPolynomial.aeval v (circuit.registers (Fin.succ (Fin.succ (0)))) = _
    simp only [circuit,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_add_form,eval_sub_form,eval_zero_form,eval_inputForm]
    simp [Q]; ring
  · change MvPolynomial.aeval v (circuit.registers (Fin.succ (Fin.succ (Fin.succ (0))))) = _
    simp only [circuit,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_add_form,eval_sub_form,eval_zero_form,eval_inputForm]
    simp [Q]; ring
  · change MvPolynomial.aeval v (circuit.registers (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0)))))) = _
    simp only [circuit,Program.registers,Fin.cons_zero,Fin.cons_succ,eval_registerForm,
      eval_add_form,eval_sub_form,eval_zero_form,eval_inputForm]
    simp [Q]; ring

/-- The actual J slice pairs each coefficient with its vector feature. -/
theorem formula (v : Plane) (u : Coeff) :
    probe v u = dot u.1 v + dot u.2.1 (W v) + Q v * dot u.2.2 v := by
  change MvPolynomial.aeval v (J witness (slice u) ()) = _
  rw [J_apply]
  simp only [witness,slice,LinearMap.coe_mk,AddHom.coe_mk,map_zero,formVariation_register,
    Pi.zero_apply,add_zero,eval_add_form,scale,eval_registerForm,eval_sub_form,eval_inputForm]
  simp only [map_add,map_smul,map_sub,registers]
  simp [dot,W,Q]
  ring

end Incidence.Three.Design
