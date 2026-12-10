module

public import CRT.Analytic.Feedback.QuadraticBranches

@[expose] public section

namespace Incidence.QuadraticFeedback

open Complex Set

/-- The explicit slit roots have the same sign at I and opposite signs
at -I. No constant sign change on each chart can make both agree. -/
theorem slit_no_constant_sign_correction (s t : ℂ) (hs : s ≠ 0) :
    ¬ EqOn (fun q => s * slitRoot q) (fun q => t * oppositeSlitRoot q)
      (slitPlane ∩ (Neg.neg ⁻¹' slitPlane)) := by
  intro h
  have hi : I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hni : -I ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp))
  have hi' : I ∈ slitPlane ∩ (Neg.neg ⁻¹' slitPlane) := ⟨hi, hni⟩
  have hni' : -I ∈ slitPlane ∩ (Neg.neg ⁻¹' slitPlane) :=
    ⟨hni, by change -(-I) ∈ slitPlane; simpa using hi⟩
  have hI := h hi'
  have hNI := h hni'
  change s * slitRoot I = t * oppositeSlitRoot I at hI
  change s * slitRoot (-I) = t * oppositeSlitRoot (-I) at hNI
  have hn : ∀ q ∈ slitPlane, slitRoot q ≠ 0 := by
    intro q _ hq
    exact exp_ne_zero _ hq
  rw [← slit_transition_points.1] at hI
  have hsame : s = t := mul_right_cancel₀ (hn I hi) hI
  subst t
  have hsameRoot := mul_left_cancel₀ hs hNI
  have hv : slitRoot (-I) = -(slitRoot (-I)) :=
    slit_transition_points.2.trans (congrArg Neg.neg hsameRoot.symm)
  apply hn (-I) hni
  linear_combination hv / 2

end Incidence.QuadraticFeedback
