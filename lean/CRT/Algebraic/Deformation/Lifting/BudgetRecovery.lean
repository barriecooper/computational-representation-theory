module

public import CRT.Algebraic.Deformation.Lifting.BudgetLower

/-! # Recovery even on the boundary of the scaled ball -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)
variable (L : ℝ → X →L[ℝ] Y)

/-- L is the difference quotient off zero. Its value at zero does not matter. -/
def path (t : ℝ) := A + t • (L t).toLinearMap

omit [FiniteDimensional ℝ X] in
/-- Evaluate a first-order path with the time scale moved onto the input. -/
theorem path_apply (t : ℝ) (x : X) : path A L t x = A x + L t (t • x) := by
  rw [map_smul]
  rfl

/-- Approximate a feasible kernel direction while reserving room for the active correction. -/
theorem recover (hR : 0 < R)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (z : ker A) (hz : ‖z‖ ≤ R) :
    ∃ x : ℝ → X, (∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * ‖x t‖ ≤ R) ∧
      Tendsto (fun t => t • x t) (𝓝[≠] 0) (𝓝 z.val) ∧
      Tendsto (fun t => path A L t (x t) - y) (𝓝[≠] 0)
        (𝓝 (velocity A B z - (range A)ᗮ.starProjection y)) := by
  let w := (reconstruct A (y - B z.val)).val
  let a := fun t : ℝ => R / (R + |t| * ‖w‖)
  let x := fun t : ℝ => a t • (t⁻¹ • z.val + w)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 1) := by
    have hd : Tendsto (fun t : ℝ => R + |t| * ‖w‖) (𝓝[≠] 0) (𝓝 R) := by
      simpa using (ht.abs.mul_const ‖w‖).const_add R
    have aux := (tendsto_const_nhds (x := R)).div hd hR.ne'
    rw [div_self hR.ne'] at aux
    exact aux
  have eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t • x t = a t • (z.val + t • w) := by
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    unfold x
    rw [smul_comm t,smul_add,smul_inv_smul₀ ne]
  have tz : Tendsto (fun t => t • x t) (𝓝[≠] 0) (𝓝 z.val) := by
    refine Tendsto.congr' (eq.mono fun _ h => h.symm) ?_
    simpa using ha.smul (tendsto_const_nhds (x := z.val) |>.add
      (ht.smul (tendsto_const_nhds (x := w))))
  refine ⟨x,?_,tz,?_⟩
  · filter_upwards [eq] with t e
    rw [← Real.norm_eq_abs,← norm_smul,e,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < a t by unfold a; positivity)]
    have b := (norm_add_le z.val (t • w)).trans (add_le_add_left hz _)
    rw [norm_smul,Real.norm_eq_abs] at b
    exact (mul_le_mul_of_nonneg_left b (show 0 ≤ a t by unfold a; positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  · have ax : Tendsto (fun t => A (x t)) (𝓝[≠] 0) (𝓝 (A w)) := by
      simp only [x,map_smul,map_add,mem_ker.mp z.property,smul_zero,zero_add]
      simpa using
        (show Tendsto (fun t => a t • A w) (𝓝[≠] 0) (𝓝 ((1 : ℝ) • A w)) from
          ha.smul tendsto_const_nhds)
    have e : A w + B.toContinuousLinearMap z.val - y =
        velocity A B z - (range A)ᗮ.starProjection y := by
      change A (reconstruct A _).val + B z.val - y =
        (range A)ᗮ.starProjection (B z.val) - _
      rw [reconstruct_image,map_sub,Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_orthogonal_val]
      abel
    rw [← e]
    simp only [path_apply]
    exact (ax.add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hL.prodMk_nhds tz))).sub_const y

end Incidence.Budget
