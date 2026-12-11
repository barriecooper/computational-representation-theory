module

public import CRT.Complexity.SectionProfiles
public import CRT.Analytic.MEL.Results.PowerEight

@[expose] public section

namespace Incidence

open Set

/-- The MEL budget regions calibrate both sides of the local threshold
using the existing actual eighth-power witnesses and lower bounds. -/
theorem mel_power8_budget_regions :
    melClass.budgetRegion punctured (fun x => x ^ 8) 1 = ∅ ∧
      melClass.budgetRegion punctured (fun x => x ^ 8) 2 = punctured := by
  have hnone : melClass.budgetRegion punctured (fun x => x ^ 8) 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨V, hV⟩ := hx
    exact mel_power8_local_lower V.property.1 ⟨x, V.property.2.1⟩ V.property.2.2 hV
  refine ⟨hnone, Subset.antisymm (melClass.budgetRegion_subset 2) ?_⟩
  intro x hx
  exact (melClass.pointCost_le_iff).mp (mel_power8_point_cost hx).le

theorem mel_power8_compact_patch_bound {K : Set ℂ} (hK : IsCompact K)
    (h : K ⊆ punctured) :
    (∃ (N : ℕ) (D : Fin N → Set ℂ), K ⊆ ⋃ j, D j ∧
      ∀ j, IsOpen (D j) ∧ D j ⊆ punctured ∧ melClass.Within (D j) (fun x => x ^ 8) 2) ∧
    ¬ melClass.Within punctured (fun x => x ^ 8) 2 :=
  ⟨(melClass.compact_budget_cover hK 2).mp (mel_power8_budget_regions.2.symm ▸ h),
    mel_power8_global_lower⟩

end Incidence
