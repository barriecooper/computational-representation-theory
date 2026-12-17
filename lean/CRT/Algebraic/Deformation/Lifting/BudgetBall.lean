module

public import CRT.Algebraic.Deformation.Lifting.FrameMotion
public import CRT.Algebraic.Deformation.Lifting.CommutingRepair

/-! # Attained residuals in the original input metric -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

variable (D : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)

omit [FiniteDimensional ℝ Y] in
theorem exists_fit :
    ∃ x, ‖x‖ ≤ max R 0 ∧ ∀ u, ‖u‖ ≤ max R 0 → ‖D x - y‖ ≤ ‖D u - y‖ := by
  have h : (Metric.closedBall (0 : X) (max R 0)).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (le_max_right _ _)⟩
  have c : Continuous (fun u => ‖D u - y‖) :=
    (D.continuous_of_finiteDimensional.sub continuous_const).norm
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn h c.continuousOn
  simp only [Metric.mem_closedBall,dist_zero_right] at hx
  exact ⟨x,hx,fun u hu => hmin (by simpa using hu : u ∈ Metric.closedBall (0 : X) (max R 0))⟩

def fit := (exists_fit D y R).choose

def value := ‖D (fit D y R) - y‖

omit [FiniteDimensional ℝ Y] in
theorem feasible (h : 0 ≤ R) : ‖fit D y R‖ ≤ R :=
  (exists_fit D y R).choose_spec.1.trans (max_eq_left h).le

omit [FiniteDimensional ℝ Y] in
theorem least (u : X) (hu : ‖u‖ ≤ R) : value D y R ≤ ‖D u - y‖ :=
  (exists_fit D y R).choose_spec.2 u (hu.trans (le_max_left _ _))

omit [FiniteDimensional ℝ Y] in
theorem zero : value D y 0 = ‖y‖ := by
  have e := norm_le_zero_iff.mp (feasible D y 0 le_rfl)
  simp [value,e]

omit [FiniteDimensional ℝ Y] in
theorem vanishes (h : 0 ≤ R) :
    value D y R = 0 ↔ ∃ u, ‖u‖ ≤ R ∧ D u = y := by
  constructor
  · exact fun e => ⟨_,feasible D y R h,sub_eq_zero.mp (norm_eq_zero.mp e)⟩
  rintro ⟨u,hu,e⟩
  exact le_antisymm (by simpa [e] using least D y R u hu) (norm_nonneg _)

omit [FiniteDimensional ℝ Y] in
theorem threshold (hy : y ∈ range D) (h : 0 ≤ R) :
    value D y R = 0 ↔ ‖reconstruct D y‖ ≤ R := by
  have e := (reconstruct_image D y).trans (Submodule.starProjection_eq_self_iff.mpr hy)
  rw [vanishes D y R h]
  refine ⟨?_,fun a => ⟨_,a,e⟩⟩
  rintro ⟨u,hu,he⟩
  change ‖(reconstruct D y).val‖ ≤ R
  nlinarith [reconstruction_minimum_norm D y u (he.trans e.symm),
    sq_nonneg ‖u - (reconstruct D y).val‖, norm_nonneg u]

omit [FiniteDimensional ℝ Y] in
theorem compare {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (F : U →ₗ[ℝ] Y) (h : 0 ≤ R)
    (lift : ∀ u, ∃ x, ‖x‖ ≤ ‖u‖ ∧ D x = F u) :
    value D y R ≤ value F y R := by
  obtain ⟨x,hx,e⟩ := lift (fit F y R)
  exact (least D y R x (hx.trans (feasible F y R h))).trans_eq (by rw [e]; rfl)

end Incidence.Budget
