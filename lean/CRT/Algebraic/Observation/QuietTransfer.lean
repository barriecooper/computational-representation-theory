module

public import CRT.Algebraic.Deformation.Lifting.RelativeHodge
public import CRT.Algebraic.Observation.PlaneVolume

/-!
# Residual safety with a moving or measured response

Use homogeneous norm tests, so the statements apply to every input without
choosing a unit representative. Start with `transfer` for a measured cutoff
and `lost` when the exact kernel has shrunk.
-/

@[expose] public section
noncomputable section
namespace Incidence.Quiet
open LinearMap
open scoped InnerProductSpace
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ F] [NormedSpace ℂ G] {T U : E →ₗ[ℂ] F} {H : E →ₗ[ℂ] G}
  {g c L δ τ : ℝ}

/-- Every small-residual vector must pass, including mixtures across a cutoff. -/
def Safe (T : E →ₗ[ℂ] F) (H : E →ₗ[ℂ] G) (τ c : ℝ) :=
  ∀ x, ‖T x‖ ≤ τ * ‖x‖ → ‖H x‖ ≤ c * ‖x‖

/-- Pointwise operator error. Either map can be the estimate. -/
def Close (T U : E →ₗ[ℂ] F) (δ : ℝ) := ∀ x, ‖T x - U x‖ ≤ δ * ‖x‖

omit [FiniteDimensional ℂ E] in
/-- A measurement radius shifts the residual cutoff additively. -/
theorem shift (e : Close T U δ) {x : E} (h : ‖U x‖ ≤ τ * ‖x‖) :
    ‖T x‖ ≤ (τ+δ) * ‖x‖ := by
  rw [add_mul,add_comm]
  exact (norm_le_norm_sub_add _ (U x)).trans (add_le_add (e x) h)

/-- Positive gain on the active space bounds the distance to exact silence.
The zero map also satisfies the premise for any positive gain. -/
theorem distance (gain : ∀ z ∈ (ker T)ᗮ, g * ‖z‖ ≤ ‖T z‖) (x : E) :
    g * ‖(ker T)ᗮ.starProjection x‖ ≤ ‖T x‖ := by
  have h := gain _ ((ker T)ᗮ.starProjection_apply_mem x)
  rw [Submodule.starProjection_orthogonal_val,map_sub,
    mem_ker.mp ((ker T).starProjection_apply_mem x),sub_zero] at h
  rwa [Submodule.starProjection_orthogonal_val]

/-- Transfer a kernel cap to all approximate directions. Only the monitor
on the active complement needs the Lipschitz bound L. -/
theorem transfer (hg : 0 < g) (hc : 0 ≤ c) (hl : 0 ≤ L)
    (gain : ∀ z ∈ (ker T)ᗮ, g * ‖z‖ ≤ ‖T z‖)
    (cap : ∀ z ∈ ker T, ‖H z‖ ≤ c * ‖z‖)
    (live : ∀ z ∈ (ker T)ᗮ, ‖H z‖ ≤ L * ‖z‖) (e : Close T U δ) :
    Safe U H τ (c + L*((τ+δ)/g)) := by
  intro x h
  let K := ker T
  have d : ‖Kᗮ.starProjection x‖ ≤ (τ+δ)/g * ‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hg]
    exact (distance gain x).trans (shift e h)
  have p : ‖K.starProjection x‖ ≤ ‖x‖ := K.norm_orthogonalProjectionOnto_apply_le x
  have f : H x = H (K.starProjection x) + H (Kᗮ.starProjection x) := by
    rw [Submodule.starProjection_orthogonal_val,map_sub,add_sub_cancel]
  rw [f,add_mul,mul_assoc L]
  exact (norm_add_le _ _).trans (add_le_add
    ((cap _ (K.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left p hc))
    ((live _ (Kᗮ.starProjection_apply_mem x)).trans (mul_le_mul_of_nonneg_left d hl)))

/-- Restricting exact silence to a smaller subspace charges both the old
active component and the newly lost directions to one residual budget. -/
theorem lost {K : Submodule ℂ E} (sub : ker T ≤ K) (hg : 0 ≤ g)
    (gain : ∀ z ∈ (ker T)ᗮ, g * ‖z‖ ≤ ‖T z‖) (x : E) :
    g^2 * (‖Kᗮ.starProjection x‖^2 + ‖(K ⊓ (ker T)ᗮ).starProjection x‖^2) ≤ ‖T x‖^2 := by
  rw [← Relative.nested_cost sub,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (distance gain x) _

end Incidence.Quiet
