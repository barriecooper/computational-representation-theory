module

public import Incidence.HolomorphicEMLODE
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Incidence.EMLCircuit

open Filter Topology
universe u

/-- The numerical multiplicity bound implies a logarithmic inequality. -/
theorem log_bound_of_multiplicity {n g : ℕ} (hg : 0 < g)
    (h : 2 ^ n ≤ 2 ^ (3 * g + 2) * (3 * g * (g + 1)) ^ (3 * g + 1)) :
    Real.log 2 * (n : ℝ) ≤ 17 * (g : ℝ) * Real.log ((n : ℝ) + 2) := by
  have hl : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  by_cases hng : n ≤ g
  · calc
      Real.log 2 * (n : ℝ) ≤ Real.log 2 * (g : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hng) hl0
      _ ≤ Real.log ((n : ℝ) + 2) * (g : ℝ) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ _ := by
        rw [mul_comm (Real.log ((n : ℝ) + 2))]
        exact mul_le_mul_of_nonneg_right (by linarith) (hl0.trans hl)
  · have hgn : (g : ℝ) ≤ n := by exact_mod_cast (show g ≤ n by omega)
    have hb : (0 : ℝ) < 3 * g * ((g : ℝ) + 1) := by positivity
    have hcast : (2 : ℝ) ^ n ≤
        2 ^ (3 * g + 2) * (3 * (g : ℝ) * ((g : ℝ) + 1)) ^ (3 * g + 1) := by
      exact_mod_cast h
    have hlog := Real.log_le_log (by positivity) hcast
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hb.ne'), Real.log_pow,
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hb_le : 3 * (g : ℝ) * ((g : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact mul_le_mul
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    have hblog := Real.log_le_log hb hb_le
    rw [Real.log_pow] at hblog
    norm_num at hblog
    calc
      _ ≤ (3 * (g : ℝ) + 2) * Real.log 2 +
          (3 * (g : ℝ) + 1) * Real.log (3 * (g : ℝ) * ((g : ℝ) + 1)) := by
            linarith
      _ ≤ (5 * (g : ℝ)) * Real.log ((n : ℝ) + 2) +
          (4 * (g : ℝ)) * (3 * Real.log ((n : ℝ) + 2)) := by
            exact add_le_add
              (mul_le_mul (by linarith) hl hl0 (by positivity))
              (mul_le_mul (by linarith) hblog (Real.log_nonneg (by nlinarith)) (by positivity))
      _ = _ := by ring

variable {V : Type u} {Scalar : Type*} [Fintype V] (C : EMLCircuit V Scalar)
  {s : Scalar → ℂ} {U : Set ℂ} {n : ℕ}

theorem Represents.reachable_power_log_bound (estimate : PolynomialMultiplicityEstimate.{u})
    (hn : 0 < n) (hU : U ∈ nhds 0)
    (h : C.Represents s U (fun z => z ^ (2 ^ n : ℕ))) :
    Real.log 2 * (n : ℝ) ≤ 17 * (Fintype.card C.ODEGate : ℝ) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨hg, hb⟩ := Represents.reachable_power_multiplicity_bound C estimate hn hU h
  exact log_bound_of_multiplicity hg hb

theorem Represents.reachable_power_lower_bound (estimate : PolynomialMultiplicityEstimate.{u})
    (hn : 0 < n) (hU : U ∈ nhds 0)
    (h : C.Represents s U (fun z => z ^ (2 ^ n : ℕ))) :
    (Real.log 2 * (n : ℝ)) / (17 * Real.log ((n : ℝ) + 2)) ≤
      (Fintype.card C.ODEGate : ℝ) := by
  have hl : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply (div_le_iff₀ (by positivity)).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using Represents.reachable_power_log_bound C estimate hn hU h

theorem Represents.stored_power_lower_bound (estimate : PolynomialMultiplicityEstimate.{u})
    (hn : 0 < n) (hU : U ∈ nhds 0)
    (h : C.Represents s U (fun z => z ^ (2 ^ n : ℕ))) :
    (Real.log 2 * (n : ℝ)) / (17 * Real.log ((n : ℝ) + 2)) ≤
      (C.dag.storedGateCount : ℝ) :=
  (Represents.reachable_power_lower_bound C estimate hn hU h).trans
    (by exact_mod_cast C.card_odeGate_le_storedGateCount)

theorem Represents.disk_power_lower_bound (estimate : PolynomialMultiplicityEstimate.{u})
    (hn : 0 < n) {r : ℝ} (hr : 1 < r)
    (h : C.Represents s (Metric.ball 1 r) (fun z => z ^ (2 ^ n : ℕ))) :
    (Real.log 2 * (n : ℝ)) / (17 * Real.log ((n : ℝ) + 2)) ≤
      (Fintype.card C.ODEGate : ℝ) :=
  Represents.reachable_power_lower_bound C estimate hn
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Complex.dist_eq] using hr)) h

theorem Represents.disk_stored_power_lower_bound (estimate : PolynomialMultiplicityEstimate.{u})
    (hn : 0 < n) {r : ℝ} (hr : 1 < r)
    (h : C.Represents s (Metric.ball 1 r) (fun z => z ^ (2 ^ n : ℕ))) :
    (Real.log 2 * (n : ℝ)) / (17 * Real.log ((n : ℝ) + 2)) ≤
      (C.dag.storedGateCount : ℝ) :=
  (Represents.disk_power_lower_bound C estimate hn hr h).trans
    (by exact_mod_cast C.card_odeGate_le_storedGateCount)

end Incidence.EMLCircuit
