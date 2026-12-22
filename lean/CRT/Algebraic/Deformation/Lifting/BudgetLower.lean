module

public import CRT.Algebraic.Deformation.Lifting.BudgetBall

/-! # Quantitative obstruction from the old active gap -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)

/-- Optimal residual in the projected problem on the old kernel. -/
def curve := value (velocity A B) ((range A)ᗮ.starProjection y) R

/-- A fixed-time lower estimate. L is the actual difference quotient. -/
theorem lower (L : X →L[ℝ] Y) {c t : ℝ} (hc : 0 < c)
    (gap : ∀ u : (ker A)ᗮ, c * ‖u‖ ≤ ‖A u.val‖)
    (x : X) (hx : |t| * ‖x‖ ≤ R) :
    let r := A x + L (t • x) - y
    curve A B y R ≤ ‖r‖ + ‖L - B.toContinuousLinearMap‖ * R +
      ‖B.toContinuousLinearMap‖ * (|t| * (‖r‖ + ‖y‖ + ‖L‖ * R) / c) := by
  intro r
  let z := t • x
  let u := (ker A).orthogonalProjectionOnto z
  let P := (range A)ᗮ.starProjection
  have hz : ‖z‖ ≤ R := by simpa [z,norm_smul] using hx
  have hu : ‖u‖ ≤ R := ((ker A).norm_starProjection_apply_le z).trans hz
  have ax : ‖A x‖ ≤ ‖r‖ + ‖y‖ + ‖L‖ * R := by
    calc
      _ = ‖r + y - L z‖ := by simp [r,z]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _)
        ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))))
  have dist : ‖z - u.val‖ ≤ |t| * (‖r‖ + ‖y‖ + ‖L‖ * R) / c := by
    have g := gap ⟨z - u.val,(ker A).sub_starProjection_mem_orthogonal z⟩
    change c * ‖z - u.val‖ ≤ ‖A (z - u.val)‖ at g
    rw [map_sub,mem_ker.mp u.property,sub_zero,show z = t • x from rfl,
      map_smul,norm_smul,Real.norm_eq_abs] at g
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact g.trans (mul_le_mul_of_nonneg_left ax (abs_nonneg _)))
  have pa : P (A x) = 0 := by
    unfold P
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (mem_range_self A x),sub_self]
  refine (least (velocity A B) (P y) R u hu).trans ?_
  change ‖P (B u.val) - P y‖ ≤ _
  rw [show P (B u.val) - P y = P r - P ((L - B.toContinuousLinearMap) z) -
      P (B (z - u.val)) by
    rw [show (L - B.toContinuousLinearMap) z = L z - B z from rfl]
    simp only [r,
      map_sub,map_add,pa,z]; abel]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((range A)ᗮ.norm_starProjection_apply_le r) ?_)) ?_)
  · exact ((range A)ᗮ.norm_starProjection_apply_le _).trans
      (((L - B.toContinuousLinearMap).le_opNorm z).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  · exact ((range A)ᗮ.norm_starProjection_apply_le _).trans
      ((B.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left dist (norm_nonneg _)))

end Incidence.Budget
