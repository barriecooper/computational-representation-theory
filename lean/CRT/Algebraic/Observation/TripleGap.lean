module

public import CRT.Algebraic.Observation.Placement

/-!
# Exact three-point contrast
Unequal gaps enter through the squared length of the affine annihilator.
-/

@[expose] public section
noncomputable section
namespace Incidence.Design

private theorem lower (x a b : ℝ) (u v : ℂ) :
    (a*b*(a+b))^2 ≤ (a^2+(a+b)^2+b^2)*loss ![x,x+a,x+a+b] u v := by
  let r := x^2-u.re-v.re*x
  let s := (x+a)^2-u.re-v.re*(x+a)
  let t := (x+a+b)^2-u.re-v.re*(x+a+b)
  have e : (a*b*(a+b))^2 = (b*r-(a+b)*s+a*t)^2 := by unfold r s t; ring
  rw [e]
  apply le_trans (b := (a^2+(a+b)^2+b^2)*(r^2+s^2+t^2))
  · nlinarith [sq_nonneg (b*s+(a+b)*r),sq_nonneg (b*t-a*r),sq_nonneg ((a+b)*t+a*s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [loss,Fin.sum_univ_three,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num [pow_two]
  unfold r s t
  nlinarith [sq_nonneg (u.im+v.im*x),sq_nonneg (u.im+v.im*(x+a)),
    sq_nonneg (u.im+v.im*(x+a+b))]

set_option maxHeartbeats 1600000 in
/-- Exact squared distance for nonconstant sorted triples, allowing one zero gap. -/
theorem gaps (x a b : ℝ) (h : 0 < a^2+(a+b)^2+b^2) :
    distanceSq ![x,x+a,x+a+b] = (a*b*(a+b))^2/(a^2+(a+b)^2+b^2) := by
  let S := a^2+(a+b)^2+b^2
  let v := 2*x+a+b-a*b*(a-b)/S
  let u := x^2-v*x-a*b*(a+b)*b/S
  apply le_antisymm
  · apply (candidate _ u v).trans
    simp only [loss,Fin.sum_univ_three,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [pow_two]
    unfold u v S
    apply le_of_eq
    field_simp
    ring
  apply le_ciInf; intro u
  apply le_ciInf; intro v
  rw [div_le_iff₀ h,mul_comm (loss _ _ _)]
  exact lower x a b u v

end Incidence.Design
