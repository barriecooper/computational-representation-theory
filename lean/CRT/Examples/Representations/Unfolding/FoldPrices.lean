module

public import CRT.Execution.Observers.FibreCost
public import CRT.Examples.Representations.Unfolding.SharedLeaves

/-! # Exact simulation receipts for both stages of the nested square -/

@[expose] public section

namespace Incidence.NestedSquare
open RootedPorts RootedPorts.Replay

theorem underlying (v : Fin 10) :
    folded.vertex v = (tower.forestFold.vertex (numbering.vertex v)).1 := rfl

theorem receipts :
    price folded ∅ fullPlan = (5,3) ∧ price compress ∅ fullPlan = (7,3) ∧
    price folded ∅ retained = (3,2) ∧ price compress ∅ retained = (5,4) ∧
    bulk folded Finset.univ ∅ sharedPlan = (10,9) := by decide

theorem optimal_projection :
    ∃ u, valid tower.ports Finset.univ ∅ u (outs tower.ports) = true ∧
      high ∅ u = 2 ∧ u.length = 3 := by
  have h := sticky folded (show valid expanded Finset.univ ∅ retained (outs expanded) = true
    from by decide)
  rw [receipts.2.2.1,show Finset.univ.image folded.vertex = Finset.univ by decide] at h
  obtain ⟨u,ok,peak,len⟩ := h
  exact ⟨u,ok,le_antisymm peak (optimum_shared u ok).2,len⟩

theorem reverse_simulation :
    ∃ u, valid expanded Finset.univ ∅ u (outs expanded) = true ∧
      high ∅ u ≤ 9 ∧ u.length = 10 := by
  have h := bulk_plan folded expanded.closed_all (u := sharedPlan) (by decide)
  rw [receipts.2.2.2.2] at h
  exact h

end Incidence.NestedSquare
