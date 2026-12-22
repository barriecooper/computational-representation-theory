module

public import CRT.Algebraic.Deformation.Lifting.BudgetRecovery

/-! # The positive-budget law for fixed observations -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)
variable (L : ℝ → X →L[ℝ] Y)

/-- For either sign of time and positive scaled radius, the limiting error is the normal trial value. -/
theorem law (hR : 0 < R)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap)) :
    Tendsto (fun t => value (path A L t) y (R / |t|)) (𝓝[≠] 0) (𝓝 (curve A B y R)) := by
  obtain ⟨c,hc,g⟩ := positive_gap A
  let D := B.toContinuousLinearMap
  let err := fun t : ℝ => ‖L t - D‖ * R +
    ‖D‖ * (|t| * (‖y‖ + ‖y‖ + ‖L t‖ * R) / c)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto err (𝓝[≠] 0) (𝓝 0) := by
    have s := (((hL.sub_const D).norm.mul_const R).add
      ((ht.abs.mul ((hL.norm.mul_const R).const_add (‖y‖ + ‖y‖))).div_const c |>.const_mul ‖D‖))
    simp only [D,sub_self,norm_zero,zero_mul,abs_zero,zero_div,mul_zero,add_zero] at s
    exact s
  let z := fit (velocity A B) ((range A)ᗮ.starProjection y) R
  obtain ⟨x,hx,_,hr⟩ := recover A B y R L hR hL z (feasible _ _ _ hR.le)
  have lo := he.const_sub (curve A B y R)
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hr.norm ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    have ht' := abs_pos.mpr ne
    let u := fit (path A L t) y (R / |t|)
    have hu : ‖u‖ ≤ R / |t| := feasible _ _ _ (div_nonneg hR.le ht'.le)
    have hu' : |t| * ‖u‖ ≤ R := by rw [mul_comm]; exact (le_div_iff₀ ht').mp hu
    have b : ‖path A L t u - y‖ ≤ ‖y‖ := by
      simpa [value,u] using least (path A L t) y (R / |t|) 0 (by simp; positivity)
    have l := lower A B y R (L t) hc g u hu'
    dsimp only at l
    rw [← path_apply] at l
    refine sub_le_iff_le_add.mpr (l.trans ?_)
    unfold err
    rw [← add_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b le_rfl) le_rfl)
        (abs_nonneg _)) hc.le) (norm_nonneg _))
  · filter_upwards [self_mem_nhdsWithin,hx] with t (ne : t ≠ 0) h
    exact least _ _ _ (x t) ((le_div_iff₀ (abs_pos.mpr ne)).mpr (by rw [mul_comm]; exact h))

end Incidence.Budget
