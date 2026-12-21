module

public import CRT.Algebraic.Feedback.Affine

/-!
# Closing a forced finite trajectory

Test a prescribed starting vector against the residual of the full-period
transition. For example, identity propagation requires zero total forcing
even when the starting vector is free. Only the two endpoints are identified.
Repeating a run indefinitely would also require repeating its forcing.
-/

@[expose] public section

namespace Incidence.AffineFeedback

open Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Periodic boundary condition at a specified initial state. The forcing
at tick k undergoes exactly the remaining transitions. -/
theorem periodic_iff (A : Matrix ι ι R) (b : Nat → ι → R) (z : ι → R) (n : Nat) :
    state A b z n = z ↔
      (1 - A ^ n) *ᵥ z = ∑ k ∈ Finset.range n, A ^ (n - (k + 1)) *ᵥ b k := by
  rw [state_eq_power_sum, ← equilibrium_iff_residual, eq_comm]

/-- With identity propagation the cycle sum is the only obstruction, for
every starting state, including the empty cycle. -/
theorem identity_cycle (b : Nat → ι → R) (z : ι → R) (n : Nat) :
    state 1 b z n = z ↔ ∑ k ∈ Finset.range n, b k = 0 := by
  rw [periodic_iff]
  simp [eq_comm]

end Incidence.AffineFeedback
