module

public import CRT.Algebraic.Observation.BallRecovery
public import CRT.Algebraic.Observation.FinitePath

/-!
# A fixed schedule with capped network slots

Normalize the five independent discs and the single joint Euclidean ball.
The product norm keeps these two constraints simultaneous. No assumption on
the row locations is needed for the recovery identity.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.Schedule
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
variable {I : Type} [Fintype I]

/-- Unit input coordinates in intercept, linear, slope, curvature, cubic order,
paired with one normalized vector of raw measurement errors. -/
abbrev Input (I : Type) [Fintype I] := (Fin 5 → ℂ) × EuclideanSpace ℂ I

/-- The input ball imposes five separate disc bounds and one joint noise
budget, including for repeated locations. -/
theorem unit_iff (z : Input I) :
    ‖z‖ ≤ 1 ↔ (∀ j, ‖z.1 j‖ ≤ 1) ∧ ‖z.2‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]

/-- Scaled readout. Use nonnegative radii d and noise scale δ for the cap
interpretation. A zero scale freezes its coordinate. -/
def observe (d : Fin 5 → ℝ) (δ : ℝ) (t y : I → ℝ) : Input I →ₗ[ℂ] (I → ℂ) where
  toFun z i := (t i : ℂ) * (d 0 * z.1 0 + d 1 * z.1 1 * y i) +
    (d 2 * z.1 2 * t i + d 3 * z.1 3 * (t i : ℂ)^2 +
      d 4 * z.1 4 * (t i : ℂ)^3) * (y i : ℂ)^2 + δ * z.2 i
  map_add' x z := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c z := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Extract the physical coefficient, including when its scale is zero. -/
def slope (d : Fin 5 → ℝ) : Input I →L[ℂ] ℂ :=
  (d 2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).comp
    (ContinuousLinearMap.fst ℂ _ _)

/-- The same based two-product path accounts for every row before noise. -/
theorem common (d : Fin 5 → ℝ) (δ : ℝ) (t y : I → ℝ) (z : Input I) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      ∀ i, observe d δ t y z i = read f (t i) (y i) + δ * z.2 i := by
  obtain ⟨f,h,e⟩ := mixed (d 0 * z.1 0) (d 1 * z.1 1) (d 2 * z.1 2)
    (d 3 * z.1 3) (d 4 * z.1 4)
  exact ⟨f,h,fun i => by rw [e]; rfl⟩

/-- Exact best error for arbitrary complex decoders on a prescribed schedule.
Duplicated rows remain separately charged noise coordinates. -/
theorem optimum (d : Fin 5 → ℝ) (δ : ℝ) (t y : I → ℝ) :
    IsLeast {r | ∃ D : (I → ℂ) → ℂ, ∀ z : Input I, ‖z‖ ≤ 1 →
      ‖D (observe d δ t y z) - (d 2 : ℂ) * z.1 2‖ ≤ r}
      ‖BallRecovery.invisible (observe d δ t y) (slope d)‖ :=
  BallRecovery.minimax (observe d δ t y) (slope d)

end Incidence.ProductWitnessTangent.Experiment.Schedule
