module

public import CRT.Algebraic.Deformation.UnivariateBorder

/-! # Quantitative escape in the joint two-product image -/

@[expose] public section

namespace Incidence.ProductWitnessTangent.Univariate
open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section
variable {ι : Type}

def minor (v : ι → Polynomials 1) (i j : ι) : ℂ :=
  entry (v i) 3 * entry (v j) 4 - entry (v i) 4 * entry (v j) 3

def mixed (u : ι → Polynomials 1) (i : ι) (x y : ℂ) :=
  entry (u i) 3 * y - entry (u i) 4 * x

theorem escape_identity (p : TupleProgram 1 2 ι) (d : Direction 1 2 ι) (i j : ι) :
    let z := registerDerivative p.program d.1 0
    minor (J p d) i j =
      d.2 i newest * mixed p.output j (entry z 3) (entry z 4) -
      d.2 j newest * mixed p.output i (entry z 3) (entry z 4) := by
  intro z
  simp only [minor,mixed,high_change p d _ 3 (by decide),high_change p d _ 4 (by decide),
    TupleProgram.output,high_slot _ _ 3 (by decide),high_slot _ _ 4 (by decide),z]
  ring

/-- M controls the moving readout slot and N the two high coefficients
of the newest register variation. Neither bounds all stored coefficients. -/
theorem escape_bound (p : TupleProgram 1 2 ι) (d : Direction 1 2 ι) (i j : ι)
    (ε M N : ℝ) (he : 0 ≤ ε) (hm : 0 ≤ M)
    (base : ∀ l, ‖entry (p.output l) 3‖ ≤ ε ∧ ‖entry (p.output l) 4‖ ≤ ε)
    (readout : ∀ l, ‖d.2 l newest‖ ≤ M)
    (inner : let z := registerDerivative p.program d.1 0
             ‖entry z 3‖ ≤ N ∧ ‖entry z 4‖ ≤ N) :
    ‖minor (J p d) i j‖ ≤ 4*ε*M*N := by
  let z := registerDerivative p.program d.1 0
  have part (l k) : ‖d.2 l newest * mixed p.output k (entry z 3) (entry z 4)‖ ≤
      M * (ε*N + ε*N) := by
    rw [norm_mul,mixed]
    apply mul_le_mul (readout l) _ (norm_nonneg _) hm
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (base k).1 inner.2 (norm_nonneg _) he)
      (mul_le_mul (base k).2 inner.1 (norm_nonneg _) he)
  rw [escape_identity]
  exact (norm_sub_le ..).trans ((add_le_add (part i j) (part j i)).trans (le_of_eq (by ring)))

namespace Escape

def arc (s : ℂ) : TupleProgram 1 2 (Fin 2) :=
  ⟨block s 0,![registerForm 1,inputForm 2 0 + s • registerForm 0]⟩

def moving (s : ℂ) : Direction 1 2 (Fin 2) :=
  (move 0 s⁻¹,![s⁻¹ • registerForm 0,0])

private theorem scaled (a : ℂ) (f : AffineForm r n) (v : Fin n → Polynomials r) :
    (a • f).eval v = a • f.eval v := by
  simp [AffineForm.eval,smul_smul,Finset.smul_sum,Pi.smul_apply]

theorem arc_output (s : ℂ) :
    (arc s).output = ![X 0 ^ 2,X 0 + s^2 • X 0 ^ 3] := by
  funext i
  fin_cases i <;> simp [arc,TupleProgram.output,Program.output,scaled,top,smul_smul,pow_two]
  simp [block,Program.registers]

theorem arc_velocity (s : ℂ) (hs : s ≠ 0) : J (arc s) (moving s) = velocity := by
  let dv := registerDerivative (block s 0) (move 0 s⁻¹)
  have last : dv 0 = s⁻¹ • X 0 ^ 4 := by simp [dv,moves_top,top]
  have early : dv 1 = 0 := by
    have e : (move 0 s⁻¹).prefix = 0 := by funext i; fin_cases i; rfl
    unfold dv block
    rw [registerDerivative_push,e,map_zero]
    rfl
  have mix (f g : AffineForm 1 2) (v : Fin 2 → Polynomials 1) :
      formVariation (f+s • g) 0 v dv =
        formVariation f 0 v dv + s • formVariation g 0 v dv := by
    simp [formVariation,add_smul,smul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  funext i
  rw [J_apply]
  change formVariation _ _ _ dv = _
  fin_cases i
  · change formVariation (registerForm 1) (s⁻¹ • registerForm 0) (block s 0).registers dv = X 0 ^ 3
    simp [early,scaled,top,smul_smul,hs]
  change formVariation (inputForm 2 0 + s • registerForm 0) 0 (block s 0).registers dv = X 0 ^ 4
  simp [mix,last,smul_smul,hs]

theorem velocity_minor : minor velocity 0 1 = 1 := by
  have single (i j : ℕ) : Finsupp.single (0 : Fin 1) i = Finsupp.single 0 j ↔ i = j :=
    (Finsupp.single_injective 0).eq_iff
  simp [minor,entry,velocity,coeff_X_pow,single]

theorem arc_entries (s : ℂ) :
    entry ((arc s).output 0) 3 = 0 ∧ entry ((arc s).output 0) 4 = 0 ∧
    entry ((arc s).output 1) 3 = s^2 ∧ entry ((arc s).output 1) 4 = 0 := by
  have single (i j : ℕ) : Finsupp.single (0 : Fin 1) i = Finsupp.single 0 j ↔ i = j :=
    (Finsupp.single_injective 0).eq_iff
  have x (k : ℕ) (h : 2 < k) : entry (X 0) k = 0 :=
    high_power (n := 1) 0 k h (X 0) (by simp)
  have x3 := x 3 (by decide)
  have x4 := x 4 (by decide)
  unfold entry at x3 x4
  rw [arc_output]
  simp [entry,coeff_X_pow,single,x3,x4]

/-- This particular approaching family forces an exact product of two
amplifications in every two-product realization of its observed jet. -/
theorem forced_product (s : ℂ) (p : TupleProgram 1 2 (Fin 2)) (d : Direction 1 2 (Fin 2))
    (e : p.output = (arc s).output) (h : J p d = velocity) :
    ‖s‖^2 * ‖d.2 0 newest‖ * ‖entry (registerDerivative p.program d.1 0) 4‖ = 1 := by
  have k := escape_identity p d 0 1
  obtain ⟨a,b,c,l⟩ := arc_entries s
  simp only [h,e,velocity_minor,mixed,a,b,c,l,zero_mul,sub_zero,mul_zero] at k
  have eq := congrArg norm k.symm
  rw [norm_one,norm_mul,norm_mul,norm_pow] at eq
  exact (by rw [← eq]; ring)

theorem balanced (s : ℂ) :
    (moving s).2 0 newest = s⁻¹ ∧
    entry (registerDerivative (arc s).program (moving s).1 0) 4 = s⁻¹ := by
  constructor
  · simp [moving,newest,registerForm,AffineForm.select]
  exact (congrArg (fun f => entry f 4) (moves_top s 0 0 s⁻¹)).trans (top_entries 0 s⁻¹).2

end Escape
end
end Incidence.ProductWitnessTangent.Univariate
