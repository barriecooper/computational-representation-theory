module

public import CRT.Algebraic.Deformation.Lifting.NodeDecision

/-!
# Actual separated programs on arbitrary nodes
Use nodeSlots to price the marked construction. The reproduction identity
then gives a necessary radius floor independent of angles.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
open ProductWitnessTangent ProjectiveProductPrograms MELMultivariateArithmetic
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {M : ℕ} {r : ℝ}

/-- Scale both evaluation rows and compensate the inverse readout. -/
def placed (z : Fin n → ℂ) (M : ℕ) : Decomposition n n n n :=
  scaledDecomposition ⟨nodeMatrix z,nodeMatrix z,fun k j => (nodeMatrix z)⁻¹ k j⟩ M

/-- Exact test of every operand and output slot in the closed unit disk. -/
theorem nodeSlots (hm : 1 ≤ M) (disk : ∀ j, ‖z j‖ ≤ 1) :
    slotHeight (placed z M).program ≤ M ↔ ∀ k j, ‖(nodeMatrix z)⁻¹ k j‖ ≤ (M:ℝ)^3 := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast hm
  have w (k j : Fin n) : ‖(placed z M).weight k j‖ ≤ (M:ℝ) ↔
      ‖(nodeMatrix z)⁻¹ k j‖ ≤ (M:ℝ)^3 := by
    simp only [placed,scaledDecomposition,norm_div,norm_pow,norm_natCast]
    rw [div_le_iff₀ (by positivity)]
    ring_nf
  constructor
  · intro h k j
    apply (w k j).mp
    have u := (slotHeight_le_iff _ _).mp h (.inr (k,registerSlot j))
    change ‖linearReadout (r := n+n) ((placed z M).weight k) (registerSlot j)‖ ≤ _ at u
    simpa [linearReadout,registerSlot] using u
  intro h
  have b (j i : Fin n) : ‖(placed z M).left j i‖ ≤ (M:ℝ) := by
    simp only [placed,scaledDecomposition,nodeMatrix,norm_mul,norm_pow,norm_natCast]
    exact mul_le_of_le_one_right mp.le (pow_le_one₀ (norm_nonneg _) (disk j))
  exact Decomposition.slotHeight_le _ _ b b (fun k j => (w k j).mpr (h k j))

/-- Register semantics before noise is injected. -/
theorem nodeRegisters (z : Fin n → ℂ) (M : ℕ) (f g : ℂ[X])
    (hf : f.natDegree < n) (hg : g.natDegree < n) (j : Fin n) :
    MvPolynomial.eval (Fin.addCases (fun i : Fin n => f.coeff i.val)
      (fun i : Fin n => g.coeff i.val))
      ((placed z M).program.program.registers j) =
      (M:ℂ)^2 * (f*g).eval (z j) := by
  have e (p : ℂ[X]) (h : p.natDegree < n) :
      ∑ i : Fin n, (M:ℂ)*z j^i.val*p.coeff i.val = M*p.eval (z j) := by
    rw [eval_eq_sum_range' h,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [Decomposition.program,separatedProgram_register,leftPolynomial,rightPolynomial,
    map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X,Fin.addCases_left,Fin.addCases_right,
    placed,scaledDecomposition,nodeMatrix,e f hf,e g hg,eval_mul]
  ring

/-- Register noise is divided by M squared at every node. -/
theorem nodeCompensate (z : Fin n → ℂ) (hm : 1 ≤ M) (y e : Fin n → ℂ) (k : Fin n) :
    ∑ j, (placed z M).weight k j * ((M:ℂ)^2*y j + e j) =
      ((nodeMatrix z)⁻¹ *ᵥ fun j => y j + e j/(M:ℂ)^2) k := by
  have m : (M:ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  apply Finset.sum_congr rfl
  intro j _
  simp only [placed,scaledDecomposition]
  field_simp

/-- The inverse rows reproduce every low monomial. -/
theorem reproduce (hn : 2 ≤ n) (inj : Function.Injective z) (k i : Fin n) :
    ∑ j, (nodeMatrix z)⁻¹ k j * z j^i.val = if k = i then 1 else 0 := by
  have w := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((nodeUnit hn).mpr inj))
  simpa only [Matrix.mul_apply,nodeMatrix,Matrix.one_apply] using congrFun (congrFun w k) i

/-- Necessary radius floor, even with arbitrary angles. -/
theorem nodeFloor (hn : 2 ≤ n) (hm : 1 ≤ M) (inj : Function.Injective z)
    (hr : 0 < r) (hu : r ≤ 1) (circle : ∀ j, ‖z j‖ = r)
    (h : slotHeight (placed z M).program ≤ M) : 1 ≤ n*(M:ℝ)^3*r^(n-1) := by
  let k : Fin n := ⟨n-1,by omega⟩
  have u := (nodeSlots hm (fun j => (circle j).trans_le hu)).mp h
  have b := norm_sum_le Finset.univ (fun j => (nodeMatrix z)⁻¹ k j * z j^k.val)
  rw [reproduce hn inj,ite_eq_left rfl,norm_one] at b
  have l := Finset.sum_le_card_nsmul Finset.univ _ ((M:ℝ)^3*r^(n-1))
    (fun j _ => show ‖(nodeMatrix z)⁻¹ k j * z j^k.val‖ ≤ _ by
      rw [norm_mul,norm_pow,circle];exact mul_le_mul_of_nonneg_right (u k j) (by positivity))
  simpa [mul_assoc] using b.trans l

end Incidence.BilinearTensor.Noisy
