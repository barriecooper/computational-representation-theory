module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Scalar recovery from a linear image of a complex unit ball

Include noise as another coordinate before forming the measurement map.
Scale the columns, so a zero cap needs no division. The optimal decoder
is linear even when the comparison ranges over arbitrary functions.
-/

@[expose] public section
noncomputable section
namespace Incidence.BallRecovery

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

/-- Worst-case guarantee on the closed unit ball, with no regularity
or linearity requirement on the rule. -/
def Safe (M : X →ₗ[ℂ] Y) (f : X →L[ℂ] ℂ) (D : Y → ℂ) (r : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ‖D (M x) - f x‖ ≤ r

/-- Opposite feasible inputs giving zero data bound every decoder. -/
theorem hidden {M : X →ₗ[ℂ] Y} {f : X →L[ℂ] ℂ} {D : Y → ℂ} {r : ℝ}
    (h : Safe M f D r) (x : X) (hx : ‖x‖ ≤ 1) (hz : M x = 0) : ‖f x‖ ≤ r := by
  have a := h x hx
  have b := h (-x) (by rw [norm_neg]; exact hx)
  rw [hz] at a
  rw [map_neg, hz, neg_zero, map_neg] at b
  have t := norm_sub_le (D 0 - -f x) (D 0 - f x)
  rw [show D 0 - -f x - (D 0 - f x) = 2 * f x by ring, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by simp] at t
  linarith

/-- Restrict the target to inputs that can be hidden at zero. -/
def invisible (M : X →ₗ[ℂ] Y) (f : X →L[ℂ] ℂ) : (LinearMap.ker M) →L[ℂ] ℂ :=
  f.comp (LinearMap.ker M).subtypeL

/-- Scale the opposite-data test to the operator norm, including a trivial kernel. -/
theorem lower {M : X →ₗ[ℂ] Y} {f : X →L[ℂ] ℂ} {D : Y → ℂ} {r : ℝ}
    (h : Safe M f D r) : ‖invisible M f‖ ≤ r := by
  have hr : 0 ≤ r := le_trans (norm_nonneg (D (M 0) - f 0)) (h 0 (by simp))
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  let u : ℂ := (‖x‖ : ℂ)⁻¹
  have hu : ‖u‖ = ‖x‖⁻¹ := by simp [u]
  have k : ‖(u • x : LinearMap.ker M)‖ ≤ 1 := by
    exact le_of_eq (by rw [norm_smul, hu, inv_mul_cancel₀ hp.ne'])
  have a : ‖invisible M f (u • x)‖ ≤ r :=
    hidden h (u • x : LinearMap.ker M).val k (u • x : LinearMap.ker M).property
  rw [map_smul, norm_smul, hu, inv_mul_eq_div] at a
  exact (div_le_iff₀ hp).mp a

/-- A functional vanishing on the kernel descends to the image. Extend
arbitrarily away from attainable observations. -/
theorem factor (M : X →ₗ[ℂ] Y) (g : X →ₗ[ℂ] ℂ)
    (h : LinearMap.ker M ≤ LinearMap.ker g) :
    ∃ w : Y →ₗ[ℂ] ℂ, ∀ x, w (M x) = g x := by
  let t := (LinearMap.ker M).liftQ g h
  obtain ⟨w, hw⟩ := (t.comp M.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨w, fun x => ?_⟩
  have a := LinearMap.congr_fun hw (M.rangeRestrict x)
  change w (M x) = t (M.quotKerEquivRange.symm ⟨M x, ⟨x,rfl⟩⟩) at a
  exact a.trans (congrArg t (M.quotKerEquivRange_symm_apply_image x ⟨x,rfl⟩))

/-- A norm-preserving extension of the hidden target is the error
functional of a linear decoder. -/
theorem decoder (M : X →ₗ[ℂ] Y) (f : X →L[ℂ] ℂ) :
    ∃ w : Y →ₗ[ℂ] ℂ, Safe M f w ‖invisible M f‖ := by
  obtain ⟨e, he, hn⟩ := exists_extension_norm_eq (LinearMap.ker M) (invisible M f)
  have hk : LinearMap.ker M ≤ LinearMap.ker (f.toLinearMap - e.toLinearMap) := by
    intro x hx
    change f x - e x = 0
    exact sub_eq_zero.mpr (he ⟨x,hx⟩).symm
  obtain ⟨w, hw⟩ := factor M _ hk
  refine ⟨w, fun x hx => ?_⟩
  rw [hw]
  change ‖f x - e x - f x‖ ≤ _
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, ← hn]
  exact (e.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- Exact minimax error against every rule, attained even if the image
is proper or some scaled columns vanish. -/
theorem minimax (M : X →ₗ[ℂ] Y) (f : X →L[ℂ] ℂ) :
    IsLeast {r | ∃ D, Safe M f D r} ‖invisible M f‖ := by
  obtain ⟨w, hw⟩ := decoder M f
  refine ⟨⟨w, hw⟩, ?_⟩
  rintro r ⟨D, hD⟩
  exact lower hD

end Incidence.BallRecovery
