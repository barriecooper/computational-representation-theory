module

public import CRT.Algebraic.Observation.RayPrice

/-!
# A trace-one test against individual real readings
The probe is bilinear in the chart pairing. Restrict the probe inputs
to real coordinates before using a real sum of squares.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Recovery

/-- An individual measurement on the real slice with bounded ambient norm. -/
def Admissible (v : Plane) :=
  ∃ x y : ℝ, v = ![(x : ℂ),(y : ℂ)] ∧ mass v ≤ 8

/-- Two orthogonal contrasts of squared lengths two and six. -/
def contrast (b : Bool) : Plane := if b then ![2,-1] else ![0,1]

/-- Half the normalized test in each of the two angular directions. -/
def ensemble : Witness Bool Signal where
  point b := encode (trial 3 (contrast b))
  weight b := if b then 1/444 else 1/148
  positive b := by cases b <;> norm_num
  traceOne := by
    rw [Fintype.sum_bool,encoded,encoded,(trial_exact _ _).1,(trial_exact _ _).1]
    norm_num [contrast,mass,xyz,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]

/-- The score of an individual probe, with trace normalization built in. -/
def meanResponse (v : Plane) :=
  ∑ b, ensemble.weight b * ‖instrument v (ensemble.point b)‖^2

/-- Squared Euclidean length of an arbitrary real chart point. -/
theorem real_mass (x y : ℝ) :
    mass ![(x : ℂ),(y : ℂ)] = x^2+y^2+(-x-y)^2 := by
  norm_num [mass,xyz,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

/-- On real points the bilinear quadratic equals squared Hermitian length. -/
theorem real_metric (v : Plane) (a : Admissible v) : Q v = (mass v : ℂ) := by
  obtain ⟨x,y,rfl,_⟩ := a
  rw [real_mass]
  simp [Q]

private theorem response (v : Plane) (z : Plane) :
    probe v (trial 3 z) = (Q v - 6) * dot z v := by
  rw [formula]
  simp [trial,dot]
  ring

/-- The averaged score is radial even for a single nonsymmetric competitor. -/
theorem radial (v : Plane) (a : Admissible v) :
    meanResponse v = mass v * (mass v - 6)^2 / 74 := by
  have e := real_metric v a
  obtain ⟨x,y,rfl,_⟩ := a
  simp only [meanResponse,Fintype.sum_bool,ensemble,instrument,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,response,e,norm_mul,mul_pow]
  rw [real_mass]
  generalize hq : x^2+y^2+(-x-y)^2 = q
  norm_num [contrast,dot,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw [← hq]
  ring

/-- Every allowed reading costs one and contributes at most 16/37. -/
theorem scalar_cap (v : Plane) (a : Admissible v) : meanResponse v ≤ 16/37 := by
  have h : mass v ≤ 8 := by obtain ⟨_,_,_,h⟩ := a;exact h
  rw [radial v a]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (mass v - 2))]

/-- Equality of the scalar cap forces one of two squared radii. -/
theorem contact_radius (v : Plane) (a : Admissible v) (e : meanResponse v = 16/37) :
    mass v = 2 ∨ mass v = 8 := by
  rw [radial v a] at e
  have z : (8 - mass v)*(mass v - 2)^2 = 0 := by linarith
  rcases mul_eq_zero.mp z with h|h
  · right; linarith
  left; linarith [sq_eq_zero_iff.mp h]

end Incidence.Three.Design
