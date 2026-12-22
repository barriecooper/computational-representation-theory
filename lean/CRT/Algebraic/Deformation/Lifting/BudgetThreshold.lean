module

public import CRT.Algebraic.Deformation.Lifting.BudgetLaw

/-! # The asymptotic norm threshold and the discontinuity at zero -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable (A B : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)
variable (L : ℝ → X →L[ℝ] Y)

/-- Attained limits of scaled input norms along vanishing-error families. -/
def costs : Set ℝ := {r | ∃ x : ℝ → X,
  Tendsto (fun t => |t| * ‖x t‖) (𝓝[≠] 0) (𝓝 r) ∧
  Tendsto (fun t => path A L t (x t) - y) (𝓝[≠] 0) (𝓝 0)}

/-- A failed budget eventually excludes every vanishing-error family,
even if its scaled norm oscillates. -/
theorem excluded (hR : 0 < R)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (bad : curve A B y R ≠ 0)
    (x : ℝ → X) (hx : Tendsto (fun t => path A L t (x t) - y) (𝓝[≠] 0) (𝓝 0)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), R < |t| * ‖x t‖ := by
  have h := hx.norm
  rw [norm_zero] at h
  have pos : 0 < curve A B y R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm bad)
  filter_upwards [self_mem_nhdsWithin,
    h.eventually_lt (law A B y R L hR hL) pos] with t (ne : t ≠ 0) lt
  by_contra! a
  exact (not_le.mpr lt) (least _ _ _ (x t)
    ((le_div_iff₀ (abs_pos.mpr ne)).mpr (by rw [mul_comm]; exact a)))

/-- Missing the normal range forces the scaled norm to diverge. -/
theorem escape
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (bad : (range A)ᗮ.starProjection y ∉ range (velocity A B))
    (x : ℝ → X) (hx : Tendsto (fun t => path A L t (x t) - y) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t => |t| * ‖x t‖) (𝓝[≠] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  have pos : 0 < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have e : curve A B y (max 1 b) ≠ 0 := by
    intro eq
    obtain ⟨u,_,hu⟩ := (vanishes _ _ _ pos.le).mp eq
    exact bad ⟨u,hu⟩
  filter_upwards [excluded A B y _ L pos hL e x hx] with t ht
  exact (le_max_right _ _).trans ht.le

/-- Every larger scaled radius must have zero limiting error. -/
theorem necessary (hR : 0 < R)
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    {r : ℝ} (hr : r ∈ costs A y L) (lt : r < R) :
    curve A B y R = 0 := by
  obtain ⟨x,hx,hy⟩ := hr
  have zero := hy.norm
  rw [norm_zero] at zero
  refine le_antisymm (le_of_tendsto_of_tendsto (law A B y R L hR hL) zero ?_)
    (norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin,hx.eventually (gt_mem_nhds lt)] with t (ne : t ≠ 0) h
  exact least _ _ _ (x t) ((le_div_iff₀ (abs_pos.mpr ne)).mpr (by rw [mul_comm]; exact le_of_lt h))

/-- The shortest normal lift attains the least asymptotic cost. -/
theorem minimum_cost
    (hL : Tendsto L (𝓝[≠] 0) (𝓝 B.toContinuousLinearMap))
    (hy : (range A)ᗮ.starProjection y ∈ range (velocity A B)) :
    IsLeast (costs A y L) ‖reconstruct (velocity A B) ((range A)ᗮ.starProjection y)‖ := by
  let z := reconstruct (velocity A B) ((range A)ᗮ.starProjection y)
  have e : velocity A B z.val = (range A)ᗮ.starProjection y :=
    (reconstruct_image _ _).trans (Submodule.starProjection_eq_self_iff.mpr hy)
  constructor
  · obtain ⟨x,_,hx,he⟩ := recover A B y (‖z.val‖ + 1) L (by positivity) hL z.val (by linarith)
    rw [e,sub_self] at he
    refine ⟨x,?_,he⟩
    have q := hx.norm
    simp only [norm_smul,Real.norm_eq_abs] at q
    exact q
  · intro r hr
    have nn : 0 ≤ r := by
      obtain ⟨x,hx,_⟩ := hr
      exact ge_of_tendsto hx (Eventually.of_forall fun t => by positivity)
    by_contra! h
    obtain ⟨s,a,b⟩ := exists_between h
    exact (not_le.mpr b) ((threshold _ _ s hy (nn.trans a.le)).mp
      (necessary A B y s L (nn.trans_lt a) hL hr a))

/-- Right continuity at zero for a fixed operator and target. -/
theorem small_budget (D : X →ₗ[ℝ] Y) :
    Tendsto (value D y) (𝓝[>] 0) (𝓝 ‖y‖) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lo := (ht.const_mul ‖D.toContinuousLinearMap‖).const_sub ‖y‖
  rw [mul_zero,sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have b := (D.toContinuousLinearMap.le_opNorm (fit D y r)).trans
      (mul_le_mul_of_nonneg_left (feasible D y r hr.le) (norm_nonneg _))
    have a := norm_sub_norm_le y (D (fit D y r))
    rw [norm_sub_rev] at a
    exact (sub_le_sub_left b _).trans a
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using least D y r 0 (by simpa using hr.le)

/-- Rank may jump at every nonzero t and the entire positive-budget curve
can still be constant at the unrepaired norm. -/
theorem quadratic (a : ℝ) (hR : 0 < R) :
    Tendsto (fun t : ℝ => value ((t * t) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) a (R / |t|))
      (𝓝[≠] 0) (𝓝 ‖a‖) := by
  let F := fun t : ℝ => t • (ContinuousLinearMap.id ℝ ℝ)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf : Tendsto F (𝓝[≠] 0) (𝓝 (0 : ℝ →L[ℝ] ℝ)) := by
    simpa [F] using ht.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ ℝ))
  have l := law (0 : ℝ →ₗ[ℝ] ℝ) 0 a R F hR hf
  have e (t : ℝ) : path (0 : ℝ →ₗ[ℝ] ℝ) F t = (t * t) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [path_apply,LinearMap.zero_apply,zero_add]
    exact (mul_assoc t t x).symm
  simp only [e] at l
  simpa [curve,value,velocity,Submodule.starProjection_eq_self_iff.mpr
    (show a ∈ (⊤ : Submodule ℝ ℝ) from trivial)] using l

end Incidence.Budget
