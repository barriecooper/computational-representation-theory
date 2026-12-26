module

public import CRT.Algebraic.Deformation.Results.MinimalRanks
public import CRT.Algebraic.Observation.SharpRecovery

/-!
# A diagnostic modulo affine nuisance
Measure the first output of a marked tangent on the vertical axis.
The second difference kills every square-witness tangent and reads
the extra mixed direction. All noise radii use the Euclidean norm.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- First readout of an actual marked derivative at the vertical input. -/
def vertical (m : Bool) (d : Direction 2 2 (Fin 2)) (y : ℂ) :=
  eval ![0,y] (J (binaryWitness m) d 0)

/-- The mixed lift realizes the quadratic response on the entire line. -/
theorem mixed_response : ∃ d, ∀ y, vertical true d y = y^2 := by
  obtain ⟨d,h⟩ := (obstruction_zero_iff _ _).mp binaryWitness_lifts
  refine ⟨d,fun y => ?_⟩
  rw [vertical,J_eq_dual,h]
  simp [binaryTarget]

/-- No square tangent contributes a quadratic signal on this line. -/
theorem square_response (d : Direction 2 2 (Fin 2)) :
    ∃ a b : ℂ, ∀ y, vertical false d y = a+b*y := by
  refine ⟨d.2 0 (constantSlot 2 2),d.2 0 (inputSlot 2 1),fun y => ?_⟩
  rw [vertical,J_apply]
  change eval _ (formVariation (registerForm 1) (d.2 0) (binaryWitness false).program.registers
    (registerDerivative (binaryWitness false).program d.1)) = _
  rw [formVariation_register]
  have hv : registerDerivative (binaryWitness false).program d.1 1 =
      AffineForm.eval (d.1.prefix 0).1 Program.empty.registers * X 0 +
      AffineForm.eval (d.1.prefix 0).2 Program.empty.registers * X 0 := by
    change registerDerivative ((firstGate false).push _ _) d.1 (Fin.succ (0 : Fin 1)) = _
    rw [registerDerivative_push, Fin.cons_succ]
    unfold firstGate
    simp [firstRegisterDerivative]
  rw [hv,map_add,← evaluateForm_baseline, evaluateForm_map]
  simp only [Function.comp_def, eval_X, eval_C]
  rw [evaluateForm_slots]
  simp [binaryWitness,firstGate,Program.registers,Fin.sum_univ_two]

/-- Three equally spaced readings. -/
def stencil (h : ℂ) (f : ℂ → ℂ) : EuclideanSpace ℂ (Fin 3) :=
  !₂[f 0,f h,f (2*h)]

/-- Unnormalized second difference. -/
def diff (v : EuclideanSpace ℂ (Fin 3)) := v 0 - 2*v 1 + v 2

/-- Sharp Cauchy bound, retaining a sum of squares for the slack. -/
theorem diff_bound (v : EuclideanSpace ℂ (Fin 3)) :
    ‖diff v‖^2 ≤ 6*‖v‖^2 := by
  have e : 6*‖v‖^2 = ‖diff v‖^2 +
      (2*‖v 0+v 1+v 2‖^2 + 3*‖v 0-v 2‖^2) := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [diff]
    ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- A nuisance intercept and slope together with the diagnostic coefficient. -/
def signal (h a b c : ℂ) := stencil h (fun y => a+b*y+c*y^2)

/-- The same contrast works for the whole square image and a mixed lift. -/
theorem diagnostic (h : ℂ) :
    (∀ d, diff (stencil h (vertical false d)) = 0) ∧
    ∃ d, diff (stencil h (vertical true d)) = 2*h^2 := by
  constructor
  · intro d
    obtain ⟨a,b,e⟩ := square_response d
    simp [diff,stencil,e]
    ring
  · obtain ⟨d,e⟩ := mixed_response
    exact ⟨d,by simp [diff,stencil,e]; ring⟩

/-- Exact residual after subtracting the best affine fit. -/
theorem residual (h c : ℂ) :
    6 * ‖signal h (c*h^2/3) (-2*c*h) c‖^2 = ‖2*h^2*c‖^2 := by
  have e : signal h (c*h^2/3) (-2*c*h) c =
      (c*h^2/3) • (!₂[1,-2,1] : EuclideanSpace ℂ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [signal,stencil] <;> ring
  rw [e,norm_smul]
  have a : ‖(!₂[1,-2,1] : EuclideanSpace ℂ (Fin 3))‖^2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    norm_num
  rw [mul_pow,a]
  norm_num [norm_div,norm_mul,norm_pow]
  ring

/-- Estimator for nonzero spacing. -/
def recover (h : ℂ) (v : EuclideanSpace ℂ (Fin 3)) := diff v / (2*h^2)

/-- Coefficient error with arbitrary affine nuisance and arbitrary data. -/
theorem estimation (h a b c : ℂ) (hh : h ≠ 0) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖2*h^2‖^2 * ‖recover h v - c‖^2 ≤ 6 * ‖v - signal h a b c‖^2 := by
  have e : diff (v - signal h a b c) = 2*h^2*(recover h v - c) := by
    simp [recover,diff,signal,stencil]
    field_simp
    ring
  have k := diff_bound (v - signal h a b c)
  rwa [e,norm_mul,mul_pow] at k

/-- Opposite diagnostic coefficients at zero data force every estimator
to pay at least the radius of any admissible residual. -/
theorem unavoidable (h c : ℂ) (δ r : ℝ) (F : EuclideanSpace ℂ (Fin 3) → ℂ)
    (p : ‖2*h^2*c‖^2 ≤ 6*δ^2) (hd : 0 ≤ δ)
    (bound : ∀ a b z v, ‖v - signal h a b z‖ ≤ δ → ‖F v - z‖ ≤ r) : ‖c‖ ≤ r := by
  have k (z : ℂ) (e : ‖2*h^2*z‖^2 ≤ 6*δ^2) : ‖F 0 - z‖ ≤ r := by
    apply bound (z*h^2/3) (-2*z*h)
    rw [zero_sub,norm_neg]
    apply le_of_sq_le_sq _ hd
    linarith [residual h z]
  have m := k (-c) (by simpa using p)
  have n := norm_sub_le (F 0 - -c) (F 0 - c)
  rw [show F 0 - -c - (F 0 - c) = c+c by abel,← two_mul,norm_mul,
    show ‖(2 : ℂ)‖ = 2 by simp] at n
  linarith [k c p]

end Incidence.ProductWitnessTangent
