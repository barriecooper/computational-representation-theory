module

public import CRT.Algebraic.Observation.RayPrimal

/-!
# A continuum certificate for every bounded ray design
Tilt the least direction by h. At zero its response is bounded
uniformly over the entire allowed interval.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
variable {I : Type} [Fintype I]

/-- Perturbed coefficient direction based on a vector of squared length two. -/
def tilt (h : ℝ) : Coeff := (((h-6 : ℝ) : ℂ) • ray 1,0,ray 1)

/-- Squared source length and one complete batch on the perturbed signal. -/
theorem tilted (h s : ℝ) :
    cost (tilt h) = 2*((h-6)^2+1) ∧
    power s (tilt h) = 12*s^2*(h-6+2*s^2)^2 := by
  have a : mass (ray 1) = 2 := by norm_num [mass,ray,xyz,Fin.sum_univ_succ]
  have b : mass 0 = 0 := by simp [mass,xyz,Fin.sum_univ_succ]
  have e : mix s (tilt h) = ((↑(h-6+2*s^2 : ℝ) : ℂ)) • ray 1 := by
    simp [mix,tilt,add_smul]
  rw [power,e,scale_mass]
  simp only [cost,tilt,scale_mass,a,b]
  constructor <;> ring

/-- The slack factors at both active scales. -/
theorem slack (s : ℝ) :
    192 - power s (tilt 0) = 48 * (4-s^2) * (s^2-1)^2 := by
  rw [(tilted _ _).2]
  ring

/-- The normalized test score is at most 192/74. -/
theorem capped (s : ℝ) (a : s ∈ Set.Icc (0 : ℝ) 2) :
    power s (tilt 0) ≤ 192 := by
  rw [← sub_nonneg,slack]
  have h : 0 ≤ 4-s^2 := by nlinarith [a.1,a.2]
  positivity

/-- No additional nonnegative charge can be hidden at equality. -/
theorem active (s : ℝ) (a : s ∈ Set.Icc (0 : ℝ) 2)
    (h : power s (tilt 0) = 192) : s = 1 ∨ s = 2 := by
  have z := slack s
  rw [h,sub_self,eq_comm] at z
  rcases mul_eq_zero.mp z with x|x
  · have := (mul_eq_zero.mp x).resolve_left (by norm_num)
    right; nlinarith [a.1]
  have := sq_eq_zero_iff.mp x
  left; nlinarith [a.1]

/-- One test direction prices every possible ray purchase, including repeats. -/
theorem ceiling (s : I → ℝ) (a : ∀ i, s i ∈ Set.Icc (0 : ℝ) 2)
    {τ : ℝ} (h : Clears (rays s) τ) :
    74 * τ ≤ 192 * Fintype.card I := by
  have m := (batches_clear _ _).mp h (tilt 0)
  rw [(tilted 0 0).1] at m
  have e := m.trans (Finset.sum_le_sum (fun i _ => capped (s i) (a i)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  linarith

/-- Exact lower bound at all the asserted integer prices. -/
theorem necessary_batches (s : I → ℝ) (a : ∀ i, s i ∈ Set.Icc (0 : ℝ) 2)
    (k : ℕ) (h : Clears (rays s) (288*k)) :
    111*k ≤ Fintype.card I := by
  have m := ceiling s a h
  have : 111*(k : ℝ) ≤ Fintype.card I := by linarith
  exact_mod_cast this

end Incidence.Three.Design
