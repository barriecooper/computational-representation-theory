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

variable (D : X →ₗ[ℝ] Y) (y : Y) (R : ℝ)

/-- Compactness supplies a closest response in the bounded input ball. -/
theorem exists_fit :
    ∃ x, ‖x‖ ≤ max R 0 ∧ ∀ u, ‖u‖ ≤ max R 0 → ‖D x - y‖ ≤ ‖D u - y‖ := by
  have h : (Metric.closedBall (0 : X) (max R 0)).Nonempty :=
    ⟨0,Metric.mem_closedBall_self (le_max_right _ _)⟩
  have c : Continuous (fun u => ‖D u - y‖) :=
    (D.continuous_of_finiteDimensional.sub continuous_const).norm
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn h c.continuousOn
  simp only [Metric.mem_closedBall,dist_zero_right] at hx
  exact ⟨x,hx,fun u hu => hmin (by simpa using hu : u ∈ Metric.closedBall (0 : X) (max R 0))⟩

/-- Choose a minimiser for a nonnegative radius. -/
def fit := (exists_fit D y R).choose

/-- Residual norm at the chosen fit. Use at nonnegative radii. -/
def value := ‖D (fit D y R) - y‖

/-- The chosen fit respects the input budget. -/
theorem feasible (h : 0 ≤ R) : ‖fit D y R‖ ≤ R :=
  (exists_fit D y R).choose_spec.1.trans (max_eq_left h).le

/-- Every feasible input has at least the optimal residual. -/
theorem least (u : X) (hu : ‖u‖ ≤ R) : value D y R ≤ ‖D u - y‖ :=
  (exists_fit D y R).choose_spec.2 u (hu.trans (le_max_left _ _))

/-- A literal zero budget permits only the zero vector. -/
theorem zero : value D y 0 = ‖y‖ := by
  have e := norm_le_zero_iff.mp (feasible D y 0 le_rfl)
  simp [value,e]

/-- Zero error is equivalent to an exact preimage in the ball. -/
theorem vanishes (h : 0 ≤ R) :
    value D y R = 0 ↔ ∃ u, ‖u‖ ≤ R ∧ D u = y := by
  constructor
  · exact fun e => ⟨_,feasible D y R h,sub_eq_zero.mp (norm_eq_zero.mp e)⟩
  rintro ⟨u,hu,e⟩
  exact le_antisymm (by simpa [e] using least D y R u hu) (norm_nonneg _)

/-- For a reachable target the shortest lift gives the precise threshold. -/
theorem threshold (hy : y ∈ range D) (h : 0 ≤ R) :
    value D y R = 0 ↔ ‖reconstruct D y‖ ≤ R := by
  have e := (reconstruct_image D y).trans (Submodule.starProjection_eq_self_iff.mpr hy)
  rw [vanishes D y R h]
  refine ⟨?_,fun a => ⟨_,a,e⟩⟩
  rintro ⟨u,hu,he⟩
  change ‖(reconstruct D y).val‖ ≤ R
  nlinarith [reconstruction_minimum_norm D y u (he.trans e.symm),
    sq_nonneg ‖u - (reconstruct D y).val‖, norm_nonneg u]

/-- A norm-nonincreasing lift of responses orders the entire budget curves. -/
theorem compare {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (F : U →ₗ[ℝ] Y) (h : 0 ≤ R)
    (lift : ∀ u, ∃ x, ‖x‖ ≤ ‖u‖ ∧ D x = F u) :
    value D y R ≤ value F y R := by
  obtain ⟨x,hx,e⟩ := lift (fit F y R)
  exact (least D y R x (hx.trans (feasible F y R h))).trans_eq (by rw [e]; rfl)

end Incidence.Budget
