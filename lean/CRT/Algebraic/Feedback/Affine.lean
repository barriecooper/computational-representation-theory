module

public import Mathlib.Data.Matrix.Basic

/-!
# Propagation under external forcing

Follow a linear state transition with a possibly different forcing vector
at each tick. The finite power sum separates the initial condition from
the propagated inputs. Over a ring the residual detects fixed points.
-/

@[expose] public section

namespace Incidence.AffineFeedback

open Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring R]

/-- A one-tick transition with an external forcing vector at each tick. -/
def state (A : Matrix ι ι R) (b : Nat → ι → R) (initial : ι → R) : Nat → ι → R
  | 0 => initial
  | k + 1 => A *ᵥ state A b initial k + b k

/-- Propagate each input through the remaining ticks and add the homogeneous response. -/
theorem state_eq_power_sum (A : Matrix ι ι R) (b : Nat → ι → R)
    (initial : ι → R) (n : Nat) :
    state A b initial n =
      A ^ n *ᵥ initial + ∑ k ∈ Finset.range n, A ^ (n - (k + 1)) *ᵥ b k := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state, ih, Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_range_succ, ← add_assoc]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    apply congrArg (fun forcing => A ^ (n + 1) *ᵥ initial + forcing + b n)
    apply Finset.sum_congr rfl
    intro k hk
    have h : n - (k + 1) + 1 = n - k := by
      have := Finset.mem_range.mp hk
      omega
    rw [Matrix.mulVec_mulVec, ← pow_succ', h]

/-- Sum over all intermediate states. A matrix entry is already the sum
of one-tick weights when several transitions have the same endpoints. -/
def pathWeight (A : Matrix ι ι R) : Nat → ι → ι → R
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => fun i j => ∑ u, A i u * pathWeight A k u j

/-- Summing weighted length-k paths gives the corresponding matrix-power entry. -/
theorem pathWeight_eq_pow (A : Matrix ι ι R) (k : Nat) (i j : ι) :
    pathWeight A k i j = (A ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pathWeight, pow_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pathWeight, pow_succ', Matrix.mul_apply]
    simp only [ih]

end Semiring

section Ring

variable [Ring R]

/-- Test a proposed stationary state by applying identity minus transition. -/
theorem equilibrium_iff_residual (A : Matrix ι ι R) (z b : ι → R) :
    z = A *ᵥ z + b ↔ (1 - A) *ᵥ z = b := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm]

/-- With constant forcing, the error from any equilibrium propagates
by exactly the same matrix powers as the homogeneous system. -/
theorem state_sub_equilibrium (A : Matrix ι ι R) (initial z b : ι → R)
    (hz : z = A *ᵥ z + b) (n : Nat) :
    state A (fun _ => b) initial n - z = A ^ n *ᵥ (initial - z) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    calc
      state A (fun _ => b) initial (n + 1) - z =
          (A *ᵥ state A (fun _ => b) initial n + b) - (A *ᵥ z + b) :=
        congrArg (fun equilibrium => (A *ᵥ state A (fun _ => b) initial n + b) - equilibrium) hz
      _ = A *ᵥ (state A (fun _ => b) initial n - z) := by
        rw [add_sub_add_right_eq_sub, Matrix.mulVec_sub]
      _ = A ^ (n + 1) *ᵥ (initial - z) := by
        rw [ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- An invertible residual gives a unique equilibrium for each forcing. -/
theorem equilibrium_iff_unit (A : Matrix ι ι R) (z b : ι → R)
    (U : (Matrix ι ι R)ˣ) (hU : (U : Matrix ι ι R) = 1 - A) :
    z = A *ᵥ z + b ↔ z = (↑U⁻¹ : Matrix ι ι R) *ᵥ b := by
  rw [equilibrium_iff_residual, ← hU]
  constructor
  · intro hz
    rw [← hz, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro hz
    rw [hz, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

end Ring

end Incidence.AffineFeedback
