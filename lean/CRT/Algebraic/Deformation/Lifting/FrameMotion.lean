module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import CRT.Algebraic.Deformation.Lifting.RankEscape

/-! # Moving frames, gauge independence and a higher contact -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [FiniteDimensional K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

open Module Filter
open scoped Topology
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace K U] [FiniteDimensional K U]

omit [FiniteDimensional K Y] in
theorem lift_velocity (A B : X →ₗ[K] Y) (u : ker A) :
    velocity A B u = 0 ↔ ∃ v, A v + B u = 0 := by
  change (range A)ᗮ.starProjection (B u) = 0 ↔ _
  rw [Submodule.starProjection_orthogonal_val,sub_eq_zero,eq_comm,
    Submodule.starProjection_eq_self_iff]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨-v,by rw [map_neg,h,neg_add_cancel]⟩
  · rintro ⟨v,h⟩
    exact ⟨-v,by rw [map_neg,add_eq_zero_iff_eq_neg.mp h,neg_neg]⟩

omit [FiniteDimensional K Y] in
theorem gauge (A B : X →ₗ[K] Y) (R : Module.End K X) :
    velocity A (B + A.comp R) = velocity A B := by
  apply LinearMap.ext
  intro u
  change (range A)ᗮ.starProjection (B u + A (R u)) = (range A)ᗮ.starProjection (B u)
  rw [map_add,Submodule.starProjection_orthogonal_val (A (R u)),
    Submodule.starProjection_eq_self_iff.mpr (mem_range_self _ _),sub_self,add_zero]

/-- The bound applies even to redundant frames. For a genuine frame the
left side measures constraints lost upon specialization of a fixed-size plane. -/
theorem frame (B : K → U →ₗ[K] X) (L : U →ₗ[K] X)
    (der : ∀ u, HasDerivAt (fun t => B t u) (L u) 0) :
    ∀ᶠ t in 𝓝[≠] (0 : K), finrank K ((range (B 0)).map d) +
      finrank K (range (velocity (d.comp (B 0)) (d.comp L))) ≤
      finrank K ((range (B t)).map d) := by
  have e (u : U) : HasDerivAt (fun t => d (B t u)) (d (L u)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have a := (d.toContinuousLinearMap.continuous.tendsto _).comp (der u).tendsto_slope
    convert a using 1 <;> try rfl
    funext t
    simp [slope_def_module]
  filter_upwards [variation (fun t => d.comp (B t)) (d.comp L) e] with t ht
  rwa [← LinearMap.range_comp,← LinearMap.range_comp]

/-- An injective frame of lines tangent to the kernel of second projection.
The response gains rank despite a zero derivative. -/
theorem higher_contact :
    let F := fun t : ℝ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod ((t * t) • LinearMap.id)
    let A := fun t => (LinearMap.snd ℝ ℝ ℝ).comp (F t)
    (∀ t, Function.Injective (F t)) ∧ (∀ u, HasDerivAt (fun t => A t u) 0 0) ∧
      range (A 0) = ⊥ ∧ ∀ t ≠ 0, range (A t) = ⊤ := by
  intro F A
  refine ⟨fun _ _ _ e => congrArg Prod.fst e, ?_, ?_, ?_⟩
  · intro u
    have h := hasDerivAt_id' (0 : ℝ)
    change HasDerivAt (fun t : ℝ => t * t * u) 0 0
    simpa using (h.mul h).mul_const u
  · exact range_eq_bot.mpr (LinearMap.ext fun u => show (0 : ℝ) * 0 * u = 0 by simp)
  · intro t ht
    apply range_eq_top.mpr
    intro u
    exact ⟨u / (t * t),mul_div_cancel₀ u (mul_ne_zero ht ht)⟩

end Incidence.Relative
