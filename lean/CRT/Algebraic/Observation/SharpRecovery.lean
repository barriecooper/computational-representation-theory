module

public import CRT.Algebraic.Observation.SingularOrder

/-!
# Sharp absolute recovery under bounded Euclidean noise

Restrict to the orthogonal complement of the kernel. Orthogonal projection
onto the data range followed by inversion attains the minimax error. Two
opposite parameters producing the same observation certify optimality
even among nonlinear estimators.
-/

@[expose] public section
noncomputable section
namespace Incidence.Recovery
open LinearMap Module Metric
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K X] (D : X →ₗ[K] Y)

/-- A positive lower gain with an attaining unit direction. -/
structure Least (σ : ℝ) : Prop where
  /-- The inverse is bounded. -/
  pos : 0 < σ
  /-- Uniform lower bound. -/
  lower : ∀ x, σ * ‖x‖ ≤ ‖D x‖
  /-- Attainment makes the lower bound sharp. -/
  attained : ∃ x, ‖x‖ = 1 ∧ ‖D x‖ = σ

/-- The identifiable parameter space carries the inherited metric. -/
def visible := D.domRestrict D.kerᗮ

omit [FiniteDimensional K X] in
/-- No further invisible parameter survives restriction. -/
theorem visible_injective : Function.Injective (visible D) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : (x : X) ∈ D.ker := hx
  exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp x.property _ h))

/-- A nonempty unit sphere suffices for attainment in finite dimension. -/
theorem exists_least [Nontrivial X] (hi : Function.Injective D) : ∃ σ, Least D σ := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X)
  have hn : (sphere (0 : X) 1).Nonempty :=
    ⟨(‖v‖⁻¹ : K) • v,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
  let := FiniteDimensional.proper K X
  obtain ⟨w,hw,h⟩ := (isCompact_sphere (0 : X) 1).exists_isMinOn hn
    D.continuous_of_finiteDimensional.norm.continuousOn
  have e := mem_sphere_zero_iff_norm.mp hw
  refine ⟨‖D w‖,?_,?_,w,e,rfl⟩
  · apply norm_pos_iff.mpr
    intro z
    have eq := hi (z.trans (map_zero D).symm)
    simp [eq] at e
  · intro x
    by_cases z : x = 0
    · simp [z]
    have b : ‖D w‖ ≤ ‖D ((‖x‖⁻¹ : K) • x)‖ :=
      h (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm z))
    rw [map_smul,norm_smul,norm_inv,RCLike.norm_coe_norm,inv_mul_eq_div] at b
    exact (le_div_iff₀ (norm_pos_iff.mpr z)).mp b

/-- Projection of noisy data onto the range, then exact inversion there. -/
def estimate (hi : Function.Injective D) (y : Y) : X :=
  (LinearEquiv.ofInjective D hi).symm (D.range.orthogonalProjectionOnto y)

/-- Uniform absolute error, quantifying over all parameters and compatible data. -/
def Risk (δ r : ℝ) (F : Y → X) := ∀ x y, ‖y - D x‖ ≤ δ → ‖F y - x‖ ≤ r

variable {D} {σ δ r : ℝ}

omit [FiniteDimensional K X] in
/-- A positive lower gain ensures injectivity. -/
theorem Least.injective (h : Least D σ) : Function.Injective D := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra e
  have := (mul_pos h.pos (norm_pos_iff.mpr e)).trans_le (h.lower x)
  simp [hx] at this

/-- The projected inverse achieves the promised error. -/
theorem upper (h : Least D σ) (δ : ℝ) : Risk D δ (δ/σ) (estimate D h.injective) := by
  intro x y hy
  apply (le_div_iff₀ h.pos).mpr
  rw [mul_comm]
  refine (h.lower _).trans (le_trans ?_ hy)
  have e : D (estimate D h.injective y) = D.range.orthogonalProjectionOnto y :=
    congrArg Subtype.val ((LinearEquiv.ofInjective D h.injective).apply_symm_apply _)
  have p := D.range.norm_orthogonalProjectionOnto_apply_le (y - D x)
  rw [map_sub,e]
  rw [map_sub,show D.range.orthogonalProjectionOnto (D x) = (⟨D x,x,rfl⟩ : D.range) from
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨D x,x,rfl⟩ : D.range)] at p
  exact p

omit [FiniteDimensional K X] in
/-- Every estimator seeing zero on both opposite inputs loses their radius. -/
theorem opposite {F : Y → X} (h : Risk D δ r F) (x : X) (hx : ‖D x‖ ≤ δ) :
    ‖x‖ ≤ r := by
  have p := h x 0 (by simpa using hx)
  have q := h (-x) 0 (by simpa using hx)
  have a := norm_sub_le (F 0 - -x) (F 0 - x)
  rw [show F 0 - -x - (F 0 - x) = x+x by abel,← two_smul K x,norm_smul] at a
  norm_num at a
  rw [sub_neg_eq_add] at q
  linarith

omit [FiniteDimensional K X] in
/-- Matching lower bound for any estimator, with no regularity assumptions. -/
theorem lower (h : Least D σ) (hd : 0 ≤ δ) {F : Y → X} (hr : Risk D δ r F) :
    δ/σ ≤ r := by
  obtain ⟨x,hx,e⟩ := h.attained
  have a : ‖((δ/σ : ℝ) : K)‖ = δ/σ := by
    rw [RCLike.norm_ofReal,abs_of_nonneg (div_nonneg hd h.pos.le)]
  have b := opposite hr (((δ/σ : ℝ) : K) • x) (by
    rw [map_smul,norm_smul,a,e,div_mul_cancel₀ _ h.pos.ne'])
  rwa [norm_smul,a,hx,mul_one] at b

/-- Exact minimax value on every nonzero identifiable space. -/
theorem sharp (D : X →ₗ[K] Y) [Nontrivial ↥D.kerᗮ] (hd : 0 ≤ δ) :
    ∃ σ, Least (visible D) σ ∧
      IsLeast {r | ∃ F, Risk (visible D) δ r F} (δ/σ) := by
  obtain ⟨σ,h⟩ := exists_least _ (visible_injective D)
  exact ⟨σ,h,⟨_,upper h δ⟩,fun _ ⟨_,hr⟩ => lower h hd hr⟩

omit [FiniteDimensional K X] in
/-- No unit direction is needed for a singleton parameter set. -/
theorem singleton [Subsingleton X] (δ : ℝ) : Risk D δ 0 (fun _ => 0) := by
  intro x _ _
  simp [Subsingleton.elim x 0]

end Incidence.Recovery
