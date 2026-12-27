module

public import CRT.Algebraic.Deformation.Lifting.GridRisk

/-!
# Aggregate and scaled error models
The decoder only uses an absolute sum bound. The opposite witnesses
already fit the inscribed box.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
variable {n M : ℕ} {δ Δ : ℝ}

/-- One Euclidean budget over all complex samples. -/
def Ball (Δ : ℝ) (e : Fin n → ℂ) := ∑ i, ‖e i‖^2 ≤ Δ^2

/-- Sharp effective box size for a Euclidean budget. -/
theorem aggregate (hn : 2 ≤ n) (hp : 0 ≤ Δ) :
    Noise (n := n) (Ball Δ) (Δ / Real.sqrt n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : n * (Δ / Real.sqrt n)^2 = Δ^2 := by
    rw [div_pow,Real.sq_sqrt np.le,mul_div_cancel₀ _ np.ne']
  constructor
  · intro e h
    unfold Ball
    rw [← eq]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖e j‖^2)
      ((Δ / Real.sqrt n)^2) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _)
  intro e h
  have d := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun i => ‖e i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at d
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply (d.trans (mul_le_mul_of_nonneg_left h np.le)).trans
  rw [← eq,mul_pow,sq (n:ℝ),mul_assoc]

/-- Compensation maps the register box exactly onto the unscaled box. -/
theorem scaledBox (hm : 1 ≤ M) (e : Fin n → ℂ) :
    Box δ e ↔ Box (δ / M^2) (fun i => e i / (M:ℂ)^2) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast hm
  simp [Box,norm_pow,div_le_div_iff_of_pos_right (show 0 < (M:ℝ)^2 by positivity)]

end Incidence.BilinearTensor.Noisy
