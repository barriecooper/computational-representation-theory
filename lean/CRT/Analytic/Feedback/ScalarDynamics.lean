module

public import CRT.Algebraic.Feedback.Quadratic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace Incidence.QuadraticFeedback

open Filter
open scoped Topology

def scalarRun (a b initial : ℂ) : Nat → ℂ
  | 0 => initial
  | n + 1 => a * scalarRun a b initial n + b

theorem scalar_error (a b initial equilibrium : ℂ) (he : a * equilibrium + b = equilibrium)
    (n : Nat) :
    scalarRun a b initial n - equilibrium = a ^ n * (initial - equilibrium) := by
  induction n with
  | zero => simp [scalarRun]
  | succ n ih =>
    calc
      _ = a * (scalarRun a b initial n - equilibrium) := by
        rw [scalarRun]
        linear_combination he
      _ = _ := by rw [ih, pow_succ']; ring

theorem scalar_accuracy (a b initial equilibrium : ℂ)
    (he : a * equilibrium + b = equilibrium) (n : Nat) :
    ‖scalarRun a b initial n - equilibrium‖ = ‖a‖ ^ n * ‖initial - equilibrium‖ := by
  rw [scalar_error a b initial equilibrium he, norm_mul, norm_pow]

theorem scalar_converges (a b initial equilibrium : ℂ)
    (he : a * equilibrium + b = equilibrium) (contractive : ‖a‖ < 1) :
    Tendsto (scalarRun a b initial) atTop (𝓝 equilibrium) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one contractive).mul_const (initial - equilibrium)
  have h : (fun n => a ^ n * (initial - equilibrium) + equilibrium) = scalarRun a b initial := by
    funext n
    rw [← scalar_error a b initial equilibrium he, sub_add_cancel]
  rw [← h]
  simpa only [zero_mul, zero_add] using ht.add
    (tendsto_const_nhds (x := equilibrium))

theorem quadratic_error (a x equilibrium e : ℂ) (he : residual a x equilibrium = 0) :
    x + a * (equilibrium + e) ^ 2 - equilibrium = 2 * a * equilibrium * e + a * e ^ 2 := by
  unfold residual at he
  linear_combination -he

/-- One-step geometric bound on a specified closed error ball. -/
theorem quadratic_error_bound (a x equilibrium e : ℂ) (he : residual a x equilibrium = 0)
    {radius ratio : ℝ} (inside : ‖e‖ ≤ radius)
    (factor : ‖2 * a * equilibrium‖ + ‖a‖ * radius ≤ ratio) :
    ‖x + a * (equilibrium + e) ^ 2 - equilibrium‖ ≤ ratio * ‖e‖ := by
  rw [quadratic_error a x equilibrium e he]
  calc
    _ ≤ ‖2 * a * equilibrium * e‖ + ‖a * e ^ 2‖ := norm_add_le _ _
    _ = (‖2 * a * equilibrium‖ + ‖a‖ * ‖e‖) * ‖e‖ := by
      rw [norm_mul (2 * a * equilibrium) e, norm_mul a (e ^ 2), norm_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add_right (mul_le_mul_of_nonneg_left inside (norm_nonneg a)) _).trans factor)
      (norm_nonneg e)

def quadraticRun (a x initial : ℂ) : Nat → ℂ
  | 0 => initial
  | k + 1 => x + a * quadraticRun a x initial k ^ 2

theorem quadratic_geometric_bound (a x initial equilibrium : ℂ) (he : residual a x equilibrium = 0)
    {radius ratio : ℝ} (inside : ‖initial - equilibrium‖ ≤ radius)
    (nonneg : 0 ≤ ratio) (small : ratio ≤ 1)
    (factor : ‖2 * a * equilibrium‖ + ‖a‖ * radius ≤ ratio) (n : Nat) :
    ‖quadraticRun a x initial n - equilibrium‖ ≤ ratio ^ n * ‖initial - equilibrium‖ := by
  induction n with
  | zero => simp [quadraticRun]
  | succ n ih =>
    have hb : ‖quadraticRun a x initial n - equilibrium‖ ≤ radius :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ nonneg small)).trans inside)
    have h := quadratic_error_bound a x equilibrium _ he hb factor
    rw [add_sub_cancel] at h
    rw [quadraticRun, pow_succ' ratio n, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih nonneg)

theorem quadratic_converges_on_ball (a x initial equilibrium : ℂ)
    (he : residual a x equilibrium = 0) {radius ratio : ℝ}
    (inside : ‖initial - equilibrium‖ ≤ radius)
    (nonneg : 0 ≤ ratio) (contractive : ratio < 1)
    (factor : ‖2 * a * equilibrium‖ + ‖a‖ * radius ≤ ratio) :
    Tendsto (quadraticRun a x initial) atTop (𝓝 equilibrium) := by
  have hr : ‖ratio‖ < 1 := by rwa [Real.norm_of_nonneg nonneg]
  have hmajor := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul_const ‖initial - equilibrium‖
  have hz : Tendsto (fun n => quadraticRun a x initial n - equilibrium) atTop (𝓝 0) :=
    squeeze_zero_norm (quadratic_geometric_bound a x initial equilibrium he inside nonneg
      contractive.le factor) (by simpa only [zero_mul] using hmajor)
  have hback := hz.add (tendsto_const_nhds (x := equilibrium))
  simpa only [zero_add, sub_add_cancel] using hback

/-- The regular equilibrium 1 of squaring has multiplier 2, and the
trajectory from 2 escapes by repeated squaring. -/
theorem regular_squaring_control :
    residual (1 : ℂ) 0 1 = 0 ∧ slope (1 : ℂ) 1 ≠ 0 ∧
      ∀ n, quadraticRun 1 0 2 n = (2 : ℂ) ^ (2 ^ n : Nat) := by
  refine ⟨by norm_num [residual], by norm_num [slope], ?_⟩
  intro n
  induction n with
  | zero => simp [quadraticRun]
  | succ n ih =>
    simp only [quadraticRun, one_mul, zero_add, ih, pow_succ (2 : Nat) n, pow_mul]

end Incidence.QuadraticFeedback
