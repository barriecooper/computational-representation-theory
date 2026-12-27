module

public import CRT.Algebraic.Observation.PlaneRisk
public import Mathlib.Data.Fintype.Sum

/-!
# A matching two-radius design
Complete the square in the inherited metric. The same certificate
works on every complex coefficient triple, not only real signals.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design

/-- Nonnegativity in the three-coordinate metric. -/
theorem mass_nonneg (z : Plane) : 0 ≤ mass z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem atCoord (x y : Plane) (c : ℂ) (i : Fin 3) :
    xyz (x + c • y) i = xyz x i + c * xyz y i := by
  fin_cases i <;> simp [xyz]; ring

private theorem square (x y : ℂ) :
    588 * ‖x + 2*y‖^2 + 312 * ‖x + 8*y‖^2 =
      288 * (‖x‖^2 + ‖y‖^2) + 612 * ‖x + 6*y‖^2 := by
  norm_num [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- The excess above the proposed floor is a sum of squared norms. -/
theorem completion (u : Coeff) :
    98 * power 1 u + 13 * power 2 u = 288 * cost u +
      612 * mass (u.1 + (6 : ℂ) • u.2.2) + 324 * mass u.2.1 := by
  have e : 588 * mass (mix 1 u) + 312 * mass (mix 2 u) =
      288 * (mass u.1 + mass u.2.2) + 612 * mass (u.1 + (6 : ℂ) • u.2.2) := by
    simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [mix,atCoord]
    exact square _ _
  unfold power cost
  linarith

/-- Separate labels for every paid copy. -/
abbrev Labels (k : ℕ) := Fin (98*k) ⊕ Fin (13*k)

/-- The first group buys scale one, the second scale two. -/
def design (k : ℕ) : Labels k → ℝ := Sum.elim (fun _ => 1) (fun _ => 2)

/-- Count batches at unit price. -/
theorem count_design (k : ℕ) : Fintype.card (Labels k) = 111*k := by
  simp [Labels];omega

/-- Every chosen scale meets the ray restriction. -/
theorem legal_design (k : ℕ) (i : Labels k) : design k i ∈ Set.Icc (0 : ℝ) 2 := by
  cases i <;> norm_num [design]

/-- The actual labelled design attains the required gain. -/
theorem primal (k : ℕ) : Clears (rays (design k)) (288*k) := by
  rw [batches_clear]
  intro u
  rw [Fintype.sum_sum_type]
  simp [design]
  have z := mul_le_mul_of_nonneg_left (show 288 * cost u ≤ 98 * power 1 u + 13 * power 2 u by
    rw [completion]
    linarith [mass_nonneg (u.1 + (6 : ℂ) • u.2.2),mass_nonneg u.2.1]) (Nat.cast_nonneg (α := ℝ) k)
  linarith

end Incidence.Three.Design
