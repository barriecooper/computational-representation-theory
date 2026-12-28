module

public import CRT.Algebraic.Observation.BinaryMeter

/-!
# Raw headroom before centering

At the one-product switch every private diagonal saturates. The doubled
solo pulse is part of calibration. At least one of its raw readings must
carry twice the private allowance, even for inhomogeneous rivals.
-/

@[expose] public section
noncomputable section
namespace Incidence.BinaryMeter
open Incidence.Pure Radial MvPolynomial ProductWitnessTangent ProjectiveProductPrograms Matrix
variable {δ P : ℝ}

private theorem tight {A D : Sq 2} (f : Fits A 1 D 1) (c : Cap A δ) (b : Cap D P)
    (a : 0 < δ) (t : 1 = 2*(δ*P)) : ‖D 0 0‖ = P := by
  have u := forced f (by decide) (by simp)
  simp only [transpose_one,inv_one,mul_one] at u
  have m := congrArg (fun M : Sq 2 => M 0 0) u
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at m
  have v := norm_add_le (D 0 0 * A 0 0) (D 0 1 * A 1 0)
  rw [m,norm_one,norm_mul,norm_mul] at v
  have w := v.trans (add_le_add (mul_le_mul_of_nonneg_left (c 0 0) (norm_nonneg _))
    (mul_le_mul (b 0 1) (c 1 0) (norm_nonneg _) ((norm_nonneg _).trans (b 0 1))))
  exact le_antisymm (b 0 0) (le_of_mul_le_mul_right (by linarith) a)

/-- First private pulse at double amplitude. -/
def doublePulse : Fin 4 → ℂ :=
  let e : Fin 2 ⊕ Fin 2 ≃ Fin (2+2) := finSumFinEquiv
  (2 : ℂ) • Pi.single (e (.inr 0)) 1

private theorem twice (p : TupleProgram 4 1 Unit) :
    eval doublePulse (homogeneousComponent 2 (p.output ())) =
      2 * polar 2 p (.inr 0) (.inr 0) := by
  let f := homogeneousComponent 2 (p.output ())
  let e : Fin 2 ⊕ Fin 2 ≃ Fin (2+2) := finSumFinEquiv
  let x : Fin 4 → ℂ := Pi.single (e (.inr 0)) 1
  have h : f.IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
  have z : eval (0 : Fin 4 → ℂ) f = 0 := by simpa using h.eval_smul (0 : ℂ) x
  change eval ((2 : ℂ) • x) f = 2 * (eval (x+x) f - eval x f - eval x f + eval 0 f)
  rw [← two_smul ℂ x,h.eval_smul,z]
  ring

/-- Sharp lower bound on the peak of the five uncentered readings of
the doubled private pulse. It applies even to nonhomogeneous programs. -/
theorem peak (a : 0 < δ) (t : 1 = 2*(δ*P)) (p : TupleProgram 4 1 Unit)
    (v : Pass 5 δ P p) {R : ℝ}
    (r : ∀ s : Fin 5, ‖eval (phase s • doublePulse) (p.output ())‖ ≤ R) : 2*P ≤ R := by
  rw [Pass,reads (by decide) (by decide),calibrated] at v
  obtain ⟨b,c,d⟩ := v
  let A := (polar 2 p).submatrix Sum.inl Sum.inl
  let D := (polar 2 p).submatrix Sum.inr Sum.inr
  have f : Fits A 1 D 1 := ofProgram (assemble p b)
  have w := weightError (N := 5) (by decide)
    (fun s => eval (phase s • doublePulse) (p.output ())) (fun _ => 0) R
    (fun s => by simpa using r s)
  rw [rayRead (by decide) (by decide),twice] at w
  have y : ‖polar 2 p (.inr 0) (.inr 0)‖ = P := tight f c d a t
  simpa [weightTwo,norm_mul,y] using w

/-- The same raw limit suffices for that pulse. Homogeneous synthesis
gives the exact value in modulus at every phase. -/
theorem attain (a : 0 < δ) (t : 1 = 2*(δ*P)) :
    ∃ p : TupleProgram 4 1 Unit, Pass 5 δ P p ∧
      ∀ s : Fin 5, ‖eval (phase s • doublePulse) (p.output ())‖ = 2*P := by
  obtain ⟨A,D,f,c,d⟩ := (identityPrice (n := 2) (k := 1) (by decide) (by decide) a
    (P := P)).mpr (by norm_num; exact t.le)
  obtain ⟨p,e,h⟩ := (bank A 1 D).mp f
  refine ⟨p,?_,fun s => ?_⟩
  · rw [Pass,reads (by decide) (by decide),calibrated,e]
    exact ⟨rfl,c,d⟩
  have w := twice p
  rw [homogeneousComponent_eq_self h,e] at w
  rw [h.eval_smul,w,norm_mul,norm_pow,phaseNorm,one_pow,one_mul,norm_mul]
  change ‖(2 : ℂ)‖ * ‖D 0 0‖ = _
  rw [tight f c d a t]
  norm_num

end Incidence.BinaryMeter
