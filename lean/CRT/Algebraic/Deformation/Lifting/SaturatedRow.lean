module

public import CRT.Algebraic.Deformation.Lifting.RegularReadout

/-!
# Equality via shifts of the vanishing polynomial
A saturated row must ignore every tail entry with residual slack.
The same row tested against smaller shifts then isolates individual coefficients.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

/-- Tail response of the inverse readout. -/
def response (z : Fin n → ℂ) := (nodeMatrix z)⁻¹ * high z

/-- Every shift fitting the product degree gives a linear identity in each row. -/
theorem shiftEquation (hn : 2 ≤ n) (inj : Function.Injective z) (k : Fin n)
    {d : ℕ} (hd : d ≤ n-2) :
    (vanish z * X^d).coeff k.val =
      -∑ l : Fin (n-1), response z k l * (vanish z).coeff (n+l.val-d) := by
  let p := vanish z * X^d
  have hp : p.natDegree ≤ 2*n-2 := by
    apply natDegree_mul_le.trans
    rw [vanishDegree,natDegree_X_pow];omega
  have e : nodeMatrix z *ᵥ (fun i => p.coeff i.val) +
      high z *ᵥ (fun i => p.coeff (n+i.val)) = 0 := by
    funext j
    rw [← splitEval hn p hp]
    simp [p,vanishEval]
  have w := congrArg ((nodeMatrix z)⁻¹).mulVec e
  simp only [mulVec_add,mulVec_mulVec,nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp ((nodeUnit hn).mpr inj)),one_mulVec,mulVec_zero] at w
  have h := congrFun (eq_neg_of_add_eq_zero_left w) k
  refine h.trans ?_
  rw [Pi.neg_apply]
  congr 1
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change response z k i * (vanish z * X^d).coeff (n+i.val) = _
  rw [coeff_mul_X_pow',ite_eq_left (by omega)]

/-- If one shift exhausts the available tail sum, every unsaturated entry
has zero response. -/
theorem slackZero (hn : 2 ≤ n) (inj : Function.Injective z) (k : Fin n)
    {d : ℕ} (hd : d ≤ n-2)
    (b : ∑ l, ‖response z k l‖ ≤ ‖(vanish z * X^d).coeff k.val‖)
    (cap : ∀ l : Fin (n-1), ‖(vanish z).coeff (n+l.val-d)‖ ≤ 1)
    (i : Fin (n-1)) (s : ‖(vanish z).coeff (n+i.val-d)‖ < 1) :
    response z k i = 0 := by
  by_contra ne
  rw [shiftEquation hn inj k hd,norm_neg] at b
  have h := b.trans (norm_sum_le _ _)
  simp only [norm_mul] at h
  exact h.not_gt (Finset.sum_lt_sum
    (fun l _ => mul_le_of_le_one_right (norm_nonneg _) (cap l))
    ⟨i,Finset.mem_univ _,mul_lt_of_lt_one_right (norm_pos_iff.mpr ne) s⟩)

/-- Remaining shifts read individual coefficients if the row has only one alias. -/
theorem singleShift (hn : 2 ≤ n) (inj : Function.Injective z) (k : Fin n)
    (i : Fin (n-1)) (h : ∀ l, l ≠ i → response z k l = 0)
    {d : ℕ} (hd : d ≤ n-2) :
    (vanish z * X^d).coeff k.val =
      -(response z k i * (vanish z).coeff (n+i.val-d)) := by
  rw [shiftEquation hn inj k hd,Finset.sum_eq_single i]
  · intro l _ ne
    rw [h l ne,zero_mul]
  simp

end Incidence.BilinearTensor.Noisy
