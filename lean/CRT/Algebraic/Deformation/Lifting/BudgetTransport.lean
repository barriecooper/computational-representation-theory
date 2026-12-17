module

public import CRT.Algebraic.Deformation.Lifting.BudgetSharing

/-! # Operator derivatives, moving data and actual restricted families -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)
variable (L : ℝ → X →L[ℝ] Y)

theorem perturb (y' : Y) (hr : 0 ≤ R) :
    value A y' R ≤ value A y R + ‖y - y'‖ := by
  let u := fit A y R
  refine (least _ _ _ u (feasible A y R hr)).trans ?_
  exact (norm_sub_le_norm_sub_add_norm_sub (A u) y y')

theorem moving {F : ℝ → X →ₗ[ℝ] Y} {g : ℝ → Y} {r : ℝ}
    (hr : 0 ≤ R) (hy : Tendsto g (𝓝[≠] 0) (𝓝 y))
    (h : Tendsto (fun t => value (F t) y (R / |t|)) (𝓝[≠] 0) (𝓝 r)) :
    Tendsto (fun t => value (F t) (g t) (R / |t|)) (𝓝[≠] 0) (𝓝 r) := by
  have lo := h.sub (hy.sub_const y).norm
  have hi := h.add (hy.const_sub y).norm
  rw [sub_self,norm_zero,sub_zero] at lo
  rw [sub_self,norm_zero,add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · exact Eventually.of_forall fun t => sub_le_iff_le_add.mpr
      (perturb (F t) (g t) _ y (div_nonneg hr (abs_nonneg t)))
  exact Eventually.of_forall fun t => perturb (F t) y _ (g t) (div_nonneg hr (abs_nonneg t))

theorem derivative (F : ℝ → X →L[ℝ] Y) (B' : X →L[ℝ] Y)
    (h : HasDerivAt F B' 0) (hr : 0 < R) :
    Tendsto (fun t => value (F t).toLinearMap y (R / |t|)) (𝓝[≠] 0)
      (𝓝 (curve (F 0).toLinearMap B'.toLinearMap y R)) := by
  refine Tendsto.congr' ?_ (law (F 0).toLinearMap B'.toLinearMap y R (slope F 0) hr h.tendsto_slope)
  filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
  have e : path (F 0).toLinearMap (slope F 0) t = (F t).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [path_apply,slope_def_module,sub_zero,map_smul]
    change F 0 x + t • (t⁻¹ • (F t x - F 0 x)) = F t x
    rw [smul_inv_smul₀ ne,add_sub_cancel]
  rw [e]

variable [FiniteDimensional ℝ Y]

theorem fixed_policy (S : Submodule ℝ X) (base : S.map A = range A) (hr : 0 < R)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap)) :
    Tendsto (fun t => value (cut (path A L t) S) y (R / |t|)) (𝓝[≠] 0)
      (𝓝 (value (X := ↥(ties A S)) (cut (velocity A B) (ties A S))
        ((range A)ᗮ.starProjection y) R)) := by
  rw [← restrict_curve S A B base y hr.le]
  let J := S.subtype.toContinuousLinearMap
  have d : Tendsto (fun t => (L t).comp J) (𝓝[≠] 0)
      (𝓝 (cut B S).toContinuousLinearMap) :=
    ((ContinuousLinearMap.isBoundedLinearMap_comp_right (G := Y) J).continuous.tendsto _).comp hL
  exact law (cut A S) (cut B S) y R (fun t => (L t).comp J) hr d

end Incidence.Budget
