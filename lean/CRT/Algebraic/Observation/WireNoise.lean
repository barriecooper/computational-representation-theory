module

public import CRT.Algebraic.Observation.PowerWire

/-!
# Centring the power and pricing both tangent channels

`centred` identifies the quadratic correction after affine alignment.
`tangentPrice` is the exact complex linearized experiment, without a
claim that its price is globally exact on the nonlinear graph.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
open Polynomial

/-- Subtract the value and tangent at one. The remaining second
coefficient is the half-Hessian of the wire, including for m = 1. -/
theorem centred (m : ℕ) :
    let n : ℕ := 2^m
    let P : Polynomial ℂ := (X+1)^n - 1 - C (n : ℂ)*X
    P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧ P.coeff 2 = (n.choose 2 : ℂ) := by
  dsimp only
  simp only [coeff_sub,coeff_X_add_one_pow,coeff_C_mul,coeff_X,coeff_one]
  norm_num

/-- The optional second sensor has gain d. The target has gain a.
Write the squared joint noise budget as (1+d²)r². -/
def TangentSafe (a d r : ℝ) (D : ℂ → ℂ → ℂ) (s : ℝ) :=
  ∀ h u v : ℂ, ‖u‖^2 + ‖v‖^2 ≤ (1+d^2)*r^2 →
    ‖D (h+u) (d*h+v) - a*h‖ ≤ s

/-- Exact least error for the two tangent readings against all estimators.
Use d = 0 for a padded wire and d = a for a supplied power derivative. -/
theorem tangentPrice {a d r : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    IsLeast {s | ∃ D, TangentSafe a d r D s} (a*r) := by
  have dp : 0 < 1+d^2 := by positivity
  constructor
  · refine ⟨fun x y => a*(x+d*y)/((1+d^2 : ℝ) : ℂ),?_⟩
    intro h u v e
    have nz : ((1+d^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
    have price : ‖u‖+d*‖v‖ ≤ (1+d^2)*r := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left e dp.le,sq_nonneg (d*‖u‖-‖v‖)]
    have eq : (a:ℂ)*(h+u+d*(d*h+v))/((1+d^2 : ℝ) : ℂ) - a*h =
        a*(u+d*v)/((1+d^2 : ℝ) : ℂ) := by
      field_simp
      push_cast
      ring
    rw [eq,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg ha,abs_of_pos dp]
    apply (div_le_iff₀ dp).mpr
    have b := norm_add_le u ((d:ℂ)*v)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] at b
    exact (mul_le_mul_of_nonneg_left (b.trans price) ha).trans_eq (by ring)
  · rintro s ⟨D,h⟩
    have test (x : ℂ) (hx : ‖x‖ = r) : ‖D 0 0 - a*x‖ ≤ s := by
      have b := h x (-x) (-(d*x)) (by
        rw [norm_neg,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,hx]
        exact le_of_eq (by ring))
      simpa only [add_neg_cancel] using b
    have nr : ‖(r:ℂ)‖ = r := by simp [abs_of_nonneg hr]
    have p := test r nr
    have q := test (-r) (by rw [norm_neg,nr])
    have t := norm_sub_le (D 0 0 - a*(-r:ℂ)) (D 0 0 - a*(r:ℂ))
    rw [show D 0 0 - a*(-r:ℂ) - (D 0 0 - a*(r:ℂ)) = 2*((a:ℂ)*r) by ring,
      norm_mul,norm_mul,nr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
      show ‖(2:ℂ)‖ = 2 by simp] at t
    linarith

end Incidence.Transcript
