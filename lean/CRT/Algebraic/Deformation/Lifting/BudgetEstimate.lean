module

public import CRT.Algebraic.Deformation.Lifting.BudgetLaw

/-! # Explicit recovery error at nonzero time -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)

omit [FiniteDimensional ℝ X] in
/-- Reserve enough scaled radius for the bounded old-image correction.
The scaled point moves by at most twice the reserve. -/
theorem reserve {z w : X} (hz : ‖z‖ ≤ R) (hR : 0 < R) {t : ℝ}
    (small : |t| * ‖w‖ ≤ R) :
    ∃ a : ℝ, ‖a • z + t • w‖ ≤ R ∧ ‖a • z + t • w - z‖ ≤ 2 * (|t| * ‖w‖) := by
  let b := |t| * ‖w‖ / R
  have hb : 0 ≤ b := by unfold b; positivity
  have h : b ≤ 1 := (div_le_one hR).mpr small
  have e : b * R = |t| * ‖w‖ := div_mul_cancel₀ _ hR.ne'
  refine ⟨1-b,?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h)]
  rw [sub_smul,one_smul,show z - b • z + t • w - z = t • w - b • z by abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hz hb]

theorem upper (L : X →L[ℝ] Y) {c t : ℝ} (hc : 0 < c)
    (gap : ∀ u : (ker A)ᗮ, c * ‖u‖ ≤ ‖A u.val‖)
    (ht : t ≠ 0) (hR : 0 < R)
    (small : |t| * ((‖y‖ + ‖B.toContinuousLinearMap‖ * R) / c) ≤ R) :
    value (A + t • L.toLinearMap) y (R / |t|) ≤ curve A B y R +
      (‖L - B.toContinuousLinearMap‖ * R +
        ‖L‖ * (2 * (|t| * ((‖y‖ + ‖B.toContinuousLinearMap‖ * R) / c)))) := by
  let z := fit (velocity A B) ((range A)ᗮ.starProjection y) R
  have hz : ‖z.val‖ ≤ R := feasible (velocity A B) ((range A)ᗮ.starProjection y) R hR.le
  let w := reconstruct A (y - B z.val)
  have hw : ‖w.val‖ ≤ (‖y‖ + ‖B.toContinuousLinearMap‖ * R) / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    refine (gap w).trans ?_
    unfold w
    rw [reconstruct_image]
    exact ((range A).norm_starProjection_apply_le _).trans ((norm_sub_le _ _).trans
      (add_le_add le_rfl ((B.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))))
  have tw := mul_le_mul_of_nonneg_left hw (abs_nonneg t)
  obtain ⟨a,ha,hb⟩ := reserve R hz hR (tw.trans small)
  let x := t⁻¹ • (a • z.val) + w.val
  have tx : t • x = a • z.val + t • w.val := by
    unfold x
    rw [smul_add,smul_inv_smul₀ ht]
  have hx : ‖x‖ ≤ R / |t| := by
    rw [le_div_iff₀ (abs_pos.mpr ht),mul_comm,← Real.norm_eq_abs,← norm_smul,tx]
    exact ha
  have ax : A x + B z.val - y = velocity A B z - (range A)ᗮ.starProjection y := by
    change A x + B z.val - y = (range A)ᗮ.starProjection (B z.val) - _
    unfold x w
    rw [map_add,map_smul,map_smul,LinearMap.mem_ker.mp z.property,smul_zero,smul_zero,
      zero_add,reconstruct_image,map_sub,Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_orthogonal_val]
    abel
  refine (least _ _ _ x hx).trans ?_
  have e : (A + t • L.toLinearMap) x - y =
      (A x + B z.val - y) + ((L - B.toContinuousLinearMap) z.val + L (t • x - z.val)) := by
    change A x + t • L x - y = _ + (L z.val - B z.val + _)
    rw [map_sub,map_smul]
    abel
  rw [e,ax]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)))
  · exact ((L - B.toContinuousLinearMap).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [tx]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left tw (by norm_num))) (norm_nonneg _))

end Incidence.Budget
