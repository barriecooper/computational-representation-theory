module

public import CRT.Algebraic.Deformation.SlotForms
public import CRT.Algebraic.Deformation.Batch

/-! A redundant product can affect first-order repair even when the
observable is the identity. All seven complex slots are allowed to vary. -/

@[expose] public section
namespace Incidence.ProductWitnessTangent.SlotEnergy

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
noncomputable section

abbrev Slots := Direction 1 1 Unit

/-- The stored product is x times zero. The output is x plus a times this product. -/
def point (a : ℂ) : TupleProgram 1 1 Unit :=
  ⟨Program.empty.push (inputForm 0 0) 0,fun _ => ![0,1,a]⟩

def energy (d : Slots) : ℝ :=
  ‖(d.1 0).1 0‖^2 + ‖(d.1 0).1 1‖^2 + ‖(d.1 0).2 0‖^2 + ‖(d.1 0).2 1‖^2 +
  ‖d.2 () 0‖^2 + ‖d.2 () 1‖^2 + ‖d.2 () 2‖^2

private theorem form (v : Fin 1 → Polynomials 1) (f : AffineForm 1 1) :
    f.eval v = C (f 0) + C (f 1) * X 0 + C (f 2) * v 0 := by
  rw [AffineForm.eval,Fin.sum_univ_three]
  change _ • (1 : Polynomials 1) + _ • X 0 + _ • v 0 = _
  simp [smul_eq_C_mul]

theorem output (a : ℂ) : (point a).output = fun _ => X 0 := by
  funext i
  simp [point,TupleProgram.output,Program.output,form,Program.registers]

theorem variation (a : ℂ) (d : Slots) (i : Unit) :
    J (point a) d i = C (d.2 () 0) + C (d.2 () 1) * X 0 +
      C a * ((C ((d.1 0).2 0) + C ((d.1 0).2 1) * X 0) * X 0) := by
  have h (f : AffineForm 1 0) :
      f.eval Fin.elim0 = C (f 0) + C (f 1) * X 0 := by
    rw [AffineForm.eval,Fin.sum_univ_two]
    change _ • (1 : Polynomials 1) + _ • X 0 = _
    simp [smul_eq_C_mul]
  rw [J_apply,formVariation,form,Fin.sum_univ_three]
  change _ + (_ • (0 : Polynomials 1) + _ • (0 : Polynomials 1) +
    a • registerDerivative (point a).program d.1 0) = _
  simp [point,firstRegisterDerivative,Program.registers,smul_eq_C_mul]
  exact Or.inl (h _)

private def move (c : ℂ) (d : Slots) : Slots :=
  ⟨stageDirection 0 (c • (d.1 0).2),d.2⟩

private theorem transfer (a b : ℂ) (hb : b ≠ 0) :
    (J (point a)).range ≤ (J (point b)).range := by
  rintro _ ⟨d,rfl⟩
  refine ⟨move (a/b) d,?_⟩
  funext i
  rw [variation,variation]
  simp only [move,stageDirection_zero,Pi.smul_apply,smul_eq_mul,map_mul]
  have he : (C b : Polynomials 1) * C (a/b) = C a := by
    rw [← map_mul,mul_div_cancel₀ _ hb]
  linear_combination (C ((d.1 0).2 0) + C ((d.1 0).2 1) * X 0) * X 0 * he

theorem same_image {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (J (point a)).range = (J (point b)).range :=
  le_antisymm (transfer a b hb) (transfer b a ha)

def target : Unit → Polynomials 1 := fun _ => X 0 ^ 2

private theorem forced (a : ℂ) (d : Slots) (h : J (point a) d = target) :
    a * (d.1 0).2 1 = 1 := by
  have hh (x : ℂ) := congrArg (eval (fun _ => x)) (congrFun h ())
  simp only [variation,target,map_add,map_mul,map_pow,eval_C,eval_X] at hh
  linear_combination (hh 1 + hh (-1)) / 2 - hh 0

/-- For every nonzero readout scale the least squared slot norm for x²
is the inverse squared modulus. The observable and attainable space agree. -/
theorem minimum {a : ℂ} (ha : a ≠ 0) :
    IsLeast {q | ∃ d : Slots, J (point a) d = target ∧ energy d = q} (‖a⁻¹‖^2) := by
  constructor
  · refine ⟨⟨stageDirection 0 ![0,a⁻¹],0⟩,?_,by simp [energy]⟩
    funext i
    rw [variation]
    have he : (C a : Polynomials 1) * C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
    simp [target,← mul_assoc,he,pow_two]
  · rintro _ ⟨d,hd,rfl⟩
    have he : (d.1 0).2 1 = a⁻¹ := mul_left_cancel₀ ha ((forced a d hd).trans
      (mul_inv_cancel₀ ha).symm)
    unfold energy
    rw [he]
    nlinarith [sq_nonneg ‖(d.1 0).1 0‖,sq_nonneg ‖(d.1 0).1 1‖,
      sq_nonneg ‖(d.1 0).2 0‖,sq_nonneg ‖d.2 () 0‖,sq_nonneg ‖d.2 () 1‖,
      sq_nonneg ‖d.2 () 2‖]

/-- Separating the coefficient box preserves the feasible parameter set,
hence also this repair cost without any sample-space isometry. -/
theorem batch_minimum {a : ℂ} (ha : a ≠ 0) {n : ℕ} {Z : Fin n → Fin 1 → ℂ}
    (hz : Function.Injective (sample 2 Unit Z)) :
    IsLeast {q | ∃ d : Slots, batchJ (point a) Z d =
      (fun j i => eval (Z j) (target i)) ∧ energy d = q} (‖a⁻¹‖^2) := by
  have iff (d : Slots) : batchJ (point a) Z d = (fun j i => eval (Z j) (target i)) ↔
      J (point a) d = target := by
    let v : boundedOutputs 1 2 Unit := ⟨target,by intro i; simp [target,totalDegree_X_pow]⟩
    change sample 2 Unit Z (boundedJ (point a) d) = sample 2 Unit Z v ↔ _
    rw [hz.eq_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  simp only [iff]
  exact minimum ha

end
end Incidence.ProductWitnessTangent.SlotEnergy
