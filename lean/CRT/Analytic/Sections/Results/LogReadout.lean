module

public import CRT.Analytic.Sections.Results.LogIdentity

@[expose] public section

namespace Incidence

open Set
open scoped ENat

/-- Observable compatibility of the exponential readouts is automatic, but
the internal logarithm coordinates cannot meet the gluing hypothesis. -/
theorem log_readout_obstruction {ι : Type*} (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection Complex.exp (D i) (s i))
    (cover : (⋃ i, D i) = ({0}ᶜ : Set ℂ)) :
    (∀ i, EqOn (Complex.exp ∘ s i) id (D i)) ∧
      ¬ (∀ i j, EqOn (s i) (s j) (D i ∩ D j)) :=
  ⟨fun i _ hx => (hs i).2 hx, no_compatible_log_cover D s ho hs cover⟩

theorem log_uniform_budget_obstruction :
    let C := logIdentityClass false
    let D : Set ℂ := {0}ᶜ
    C.localCost D id = 2 ∧ C.intrinsic D id = 3 ∧ ¬ C.Within D id 2 := by
  refine ⟨logIdentity_localCost, logIdentity_globalCost, fun h => ?_⟩
  have hcut := (logIdentityClass false).intrinsic_le_iff.mpr h
  rw [logIdentity_globalCost] at hcut
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hcut

end Incidence
