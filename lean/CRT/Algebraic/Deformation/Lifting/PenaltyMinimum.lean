module

public import CRT.Algebraic.Deformation.Lifting.PenaltyRelation

@[expose] public section

namespace Incidence.Linearized

open Filter Set
open scoped RealInnerProductSpace

noncomputable section

/-- Compactness of the low base-energy sublevels separates them from the
zero set of the penalty. This implies convergence of the minimum values. -/
theorem compact_penalty_minimum {X : Type*} [TopologicalSpace X] (S : Set X)
    (E P : X → ℝ) (hS : IsCompact S) (hE : Continuous E) (hP : Continuous P)
    (hn : ∀ x ∈ S, 0 ≤ P x) (x₀ : X) (hx₀ : x₀ ∈ S) (h₀ : P x₀ = 0)
    (hmin : ∀ x ∈ S, P x = 0 → E x₀ ≤ E x)
    (u : ℝ → X) (hu : ∀ t, u t ∈ S)
    (hum : ∀ t x, x ∈ S → E (u t) + t*P (u t) ≤ E x+t*P x) :
    Tendsto (fun t : ℝ => E (u t) + t*P (u t)) atTop (nhds (E x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let bad := S ∩ {x | E x ≤ E x₀-ε/2}
  have hbad : IsCompact bad := hS.inter_right (isClosed_le hE continuous_const)
  have hup (t : ℝ) : E (u t)+t*P (u t) ≤ E x₀ := by simpa [h₀] using hum t x₀ hx₀
  have hd (t : ℝ) (hl : E x₀-ε/2 ≤ E (u t)+t*P (u t)) :
      dist (E (u t)+t*P (u t)) (E x₀) < ε := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hup t))]
    linarith
  by_cases hex : bad.Nonempty
  · obtain ⟨b,hb,hbmin⟩ := hbad.exists_isMinOn hex hP.continuousOn
    have hpb : 0 < P b := by
      refine lt_of_le_of_ne (hn b hb.1) ?_
      intro hz
      have he := hmin b hb.1 hz.symm
      have hbe : E b ≤ E x₀-ε/2 := hb.2
      linarith
    obtain ⟨a,ha,ham⟩ := hS.exists_isMinOn ⟨x₀,hx₀⟩ hE.continuousOn
    filter_upwards [eventually_ge_atTop (max 0 ((E x₀-E a)/P b))] with t ht
    apply hd
    have htn : 0 ≤ t := (le_max_left _ _).trans ht
    by_cases hbad' : u t ∈ bad
    · have hmul := (div_le_iff₀ hpb).mp ((le_max_right _ _).trans ht)
      have hp : P b ≤ P (u t) := hbmin hbad'
      have he : E a ≤ E (u t) := ham (hu t)
      have hp' := mul_le_mul_of_nonneg_left hp htn
      linarith
    · have he : E x₀-ε/2 < E (u t) := by
        apply lt_of_not_ge
        exact fun h => hbad' ⟨hu t,h⟩
      have hp := mul_nonneg htn (hn _ (hu t))
      linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he : E x₀-ε/2 < E (u t) := by
      apply lt_of_not_ge
      exact fun h => hex ⟨u t,hu t,h⟩
    apply hd
    have hp := mul_nonneg ht (hn _ (hu t))
    linarith

/-- The low normalized Rayleigh minimum of a symmetric penalty converges
on any supplied compact feasible set with a feasible constrained state. -/
theorem rayleigh_penalty_minimum {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : Set V) (hS : IsCompact S) (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (x₀ : V) (hx : x₀ ∈ S) (hk : x₀ ∈ K)
    (hmin : ∀ x ∈ S, x ∈ K → ⟪x₀,B x₀⟫ ≤ ⟪x,B x⟫) :
    ∃ u : ℝ → V, (∀ t, u t ∈ S) ∧
      (∀ t x, x ∈ S →
        ⟪u t,OperatorRelation.penalty K B t (u t)⟫ ≤ ⟪x,OperatorRelation.penalty K B t x⟫) ∧
      Tendsto (fun t => ⟪u t,OperatorRelation.penalty K B t (u t)⟫) atTop (nhds ⟪x₀,B x₀⟫) := by
  let E := fun x => ⟪x,B x⟫
  let P := fun x => ‖Kᗮ.starProjection x‖^2
  have hE : Continuous E := continuous_id.inner B.toContinuousLinearMap.continuous
  have hP : Continuous P := (Kᗮ.starProjection.continuous.norm).pow 2
  have hzero (x : V) : P x = 0 ↔ x ∈ K := by
    change ‖Kᗮ.starProjection x‖^2 = 0 ↔ _
    rw [pow_eq_zero_iff (by decide), norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff,
      K.orthogonal_orthogonal]
  have he (t : ℝ) (x : V) : ⟪x,OperatorRelation.penalty K B t x⟫ = E x+t*P x := by
    change ⟪x,B x+t • Kᗮ.starProjection x⟫ = _
    rw [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (Kᗮ.starProjection x) x]
    change E x + t * ⟪Kᗮ.starProjection x,x⟫ = _
    have hp : ⟪Kᗮ.starProjection x,x⟫ = P x := Kᗮ.re_inner_starProjection_eq_normSq x
    rw [hp]
  have h t : ∃ x ∈ S, ∀ y ∈ S, E x+t*P x ≤ E y+t*P y :=
    hS.exists_isMinOn ⟨x₀,hx⟩ (hE.add (continuous_const.mul hP)).continuousOn
  choose u hu hm using h
  refine ⟨u,hu,?_,?_⟩
  · intro t x hx'
    rw [he, he]
    exact hm t x hx'
  · simp only [he]
    exact compact_penalty_minimum S E P hS hE hP (fun _ _ => sq_nonneg _) x₀ hx
      ((hzero _).mpr hk) (fun x hx h => hmin x hx ((hzero _).mp h)) u hu hm

end

end Incidence.Linearized
