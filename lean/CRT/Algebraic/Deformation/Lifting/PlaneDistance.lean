module

public import CRT.Algebraic.Deformation.Lifting.RelativeHodge

/-! # Two directed gaps and the norm of the difference of projectors -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [FiniteDimensional K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

variable {U V : Submodule K Y}

/-- Bound the component of U missed by V. -/
def Directed (U V : Submodule K Y) (b : ℝ) :=
  ∀ y ∈ U, ‖Vᗮ.starProjection y‖ ≤ b * ‖y‖

theorem dual {b : ℝ} (bp : 0 ≤ b) (h : Directed U V b) : ∀ y ∈ Vᗮ, ‖U.starProjection y‖ ≤ b * ‖y‖ := by
  intro y hy
  let z := U.starProjection y
  by_cases hz : z = 0
  · exact (show ‖z‖ ≤ b * ‖y‖ by rw [hz,norm_zero]; positivity)
  have e : ⟪z,z⟫_K = ⟪Vᗮ.starProjection z,y⟫_K := by
    rw [Submodule.inner_starProjection_left_eq_right Vᗮ z y,
      Submodule.starProjection_eq_self_iff.mpr hy]
    have t : U.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr
      (U.starProjection_apply_mem y)
    exact (Submodule.inner_starProjection_left_eq_right U z y).symm.trans
      (by rw [t])
  have a := norm_inner_le_norm (𝕜 := K) (Vᗮ.starProjection z) y
  rw [← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at a
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖z‖^2 := (pow_two _).symm
    _ ≤ _ := a
    _ ≤ b * ‖z‖ * ‖y‖ := mul_le_mul_of_nonneg_right (h z (U.starProjection_apply_mem _)) (norm_nonneg _)
    _ = _ := by ring

theorem distance {b : ℝ} (hb : 0 ≤ b) (h : Directed U V b) (g : Directed V U b) :
    ‖U.starProjection - V.starProjection‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro y
  let a := Vᗮ.starProjection (U.starProjection y)
  let c := V.starProjection (Uᗮ.starProjection y)
  have e : (U.starProjection - V.starProjection) y = a + -c := by
    simp only [a,c,_root_.sub_apply,Submodule.starProjection_orthogonal_val,map_sub]
    abel
  have p : ⟪-c,a⟫_K = 0 :=
    (V.mem_orthogonal _).mp (Vᗮ.starProjection_apply_mem _) _ (V.neg_mem (V.starProjection_apply_mem _))
  have q : ‖a + -c‖^2 = ‖a‖^2 + ‖c‖^2 := by
    simpa only [pow_two,norm_neg] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_eq_zero_symm.mp p)
  have t := dual hb g (Uᗮ.starProjection y) (Uᗮ.starProjection_apply_mem y)
  rw [e]
  apply le_of_sq_le_sq _ (by positivity)
  rw [q,mul_pow,Submodule.norm_sq_eq_add_norm_sq_starProjection y U,mul_add]
  simp only [← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h _ (U.starProjection_apply_mem y)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) t 2)

end Incidence.Relative
