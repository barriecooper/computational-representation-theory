module

public import CRT.Algebraic.Observation.RadialObserver

/-!
# Coefficients of a program on a curved input

The two extraction formulas apply before imposing a product budget.
A path carries its second coefficient, half the acceleration.
-/

@[expose] public section
noncomputable section
namespace Incidence.Radial
open MvPolynomial MELMultivariateFiltration
variable {n : ℕ}

/-- Substitute a velocity and a second coefficient in the actual
polynomial, retaining all orders in the scale. -/
def along (x y : Fin n → ℂ) : Polynomials n →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) * Polynomial.X +
    Polynomial.C (y i) * Polynomial.X * Polynomial.X)

/-- The substituted program has the intended numerical semantics. -/
theorem along_eval (p : Polynomials n) (x y : Fin n → ℂ) (t : ℂ) :
    (along x y p).eval t = eval (t • x + t^2 • y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.eval_mul,hp,eval_X]
    congr 1
    simp [along]
    ring

private theorem flat (p : Polynomials n) (x : Fin n → ℂ) (j : ℕ) :
    (along x 0 p).coeff j = eval x (homogeneousComponent j p) := by
  have e : along x 0 p = ray p x := Polynomial.funext fun t => by
    rw [along_eval,ray_eval,smul_zero,add_zero]
  rw [e]
  simp only [ray,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]

private theorem coeffs (p : Polynomials n) (x y : Fin n → ℂ) :
    (along x y p).coeff 0 = eval 0 p ∧
    (along x y p).coeff 1 = (along x 0 p).coeff 1 ∧
    (along x y p).coeff 2 = (along x 0 p).coeff 2 + (along y 0 p).coeff 1 := by
  have base (f : Polynomials n) (a b : Fin n → ℂ) :
      (along a b f).coeff 0 = eval 0 f := by
    simpa [Polynomial.coeff_zero_eq_eval_zero] using along_eval f a b 0
  induction p using MvPolynomial.induction_on with
  | C a => simp [along,Polynomial.coeff_C]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add]
    simp only [Polynomial.coeff_add,hp.1,hp.2.1,hp.2.2,hq.1,hq.2.1,hq.2.2]
    exact ⟨trivial,trivial,by ring⟩
  | mul_X p i hp =>
    refine ⟨base _ _ _,?_⟩
    have e (a b : Fin n → ℂ) : along a b (p * X i) =
        along a b p * Polynomial.C (a i) * Polynomial.X +
        along a b p * Polynomial.C (b i) * Polynomial.X * Polynomial.X := by
      rw [map_mul]
      simp only [along,aeval_X]
      ring
    simp only [e,Polynomial.coeff_add,Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_X_zero,Polynomial.coeff_mul_C,base,hp.2.1,Pi.zero_apply,
      mul_zero,add_zero,and_self]

/-- The first derivative is insensitive to acceleration. -/
theorem first (p : Polynomials n) (x y : Fin n → ℂ) :
    (along x y p).coeff 1 = eval x (homogeneousComponent 1 p) :=
  (coeffs p x y).2.1.trans (flat p x 1)

/-- The quadratic correction must pay only for the residual after the
prescribed linear map acts on the incoming second coefficient. -/
theorem second (p : Polynomials n) (x y : Fin n → ℂ) :
    (along x y p).coeff 2 =
      eval x (homogeneousComponent 2 p) + eval y (homogeneousComponent 1 p) := by
  rw [(coeffs p x y).2.2,flat,flat]

end Incidence.Radial
