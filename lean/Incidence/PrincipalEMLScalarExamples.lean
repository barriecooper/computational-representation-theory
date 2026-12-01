module

public import Incidence.PrincipalEMLScalars

@[expose] public section

namespace Incidence.EMLCircuit.Examples

open Complex

/-- Test all the bootstrap outputs under the same valuation at an arbitrary input. -/
theorem scalar_bootstrap_control (x : ℂ) :
    scalarBootstrap.Closed ∧ scalarBootstrap.dag.storedGateCount = 20 ∧
    scalarBootstrap.evalAt scalarOne (.inr 2) x = some 0 ∧
    scalarBootstrap.evalAt scalarOne (.inr 9) x = some 2 ∧
    scalarBootstrap.evalAt scalarOne (.inr 12) x = some (log 2) ∧
    scalarBootstrap.evalAt scalarOne (.inr 16) x = some 3 ∧
    scalarBootstrap.eval scalarOne x = some (log 3) :=
  ⟨scalarBootstrap_closed, scalarBootstrap_stored, scalarBootstrap_values x⟩

theorem integer_successor_control (x : ℂ) :
    (positiveInteger 4).eval scalarOne x = some 5 ∧
    (positiveInteger 4).dag.storedGateCount = 28 := by
  constructor
  · have h := (positiveInteger_represents 4).2 x (Set.mem_univ x)
    norm_num at h
    exact h
  · rw [positiveInteger_stored]

theorem reciprocal_control (x : ℂ) :
    (positiveReciprocal 3).Closed ∧ (positiveReciprocal 3).dag.storedGateCount = 44 ∧
    (positiveReciprocal 3).eval scalarOne x = some (1 / 4) := by
  refine ⟨positiveReciprocal_closed _, by rw [positiveReciprocal_stored], ?_⟩
  have h := (positiveReciprocal_represents 3).2 x (Set.mem_univ x)
  norm_num at h ⊢
  exact h

theorem rational_control (x : ℂ) :
    (positiveRational 4 2).Closed ∧ (positiveRational 4 2).dag.storedGateCount = 48 ∧
    (positiveRational 4 2).eval scalarOne x = some (5 / 3) := by
  refine ⟨positiveRational_closed _ _, by norm_num [positiveRational_stored, max_def], ?_⟩
  have h := (positiveRational_represents 4 2).2 x (Set.mem_univ x)
  norm_num at h ⊢
  exact h

end Incidence.EMLCircuit.Examples
