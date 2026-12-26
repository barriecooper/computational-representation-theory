module

public import CRT.Algebraic.Observation.PlaneRates

/-!
# Projected first variation in the original twelve labels
The derivative on the limiting blind copy splits into a diagonal range
vector and an anti-diagonal normal vector.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module LinearMap
open scoped InnerProductSpace

/-- Coincidence keeps the labels. -/
theorem coincident : finrank ℂ (observe (batches 1)).range = 4 := by
  apply four _ false (by norm_num [batches,ray,D])
  intro i _
  simp [batches]

/-- Off coincidence the second free orbit recovers the last two dimensions. -/
theorem separated {s : ℝ} (h : s ≠ 0) (k : s^2 ≠ 1) :
    Function.Injective (observe (batches s)) := by
  rw [select _ false (by norm_num [batches,ray,D])]
  refine ⟨true,?_,?_⟩
  · intro e
    simpa [batches,ray,h] using congrFun e 1
  · have a : (s : ℂ)^2 ≠ 1 := by exact_mod_cast k
    norm_num [batches,ray,Q]
    intro e
    apply a
    linear_combination e / 2

/-- Pack the same data into a Hilbert space. -/
def packed (s : ℝ) : Coeff →ₗ[ℂ] EuclideanSpace ℂ (Bool × G) where
  toFun u := WithLp.toLp 2 fun p => observe (batches s) u p.1 p.2
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Secant divided by the signed gap on the blind plane, extended at one. -/
def secant (s : ℝ) (z : Plane) : EuclideanSpace ℂ (Bool × G) :=
  WithLp.toLp 2 fun p => if p.1 then
    2*(s : ℂ)*(s+1)*dot z (act p.2 (ray 1)) else 0

private theorem blind_row (s : ℝ) (z : Plane) (g : G) :
    probe (act g (ray s)) (trial 1 z) =
      ((s : ℂ)-1)*(2*(s : ℂ)*(s+1)*dot z (act g (ray 1))) := by
  rw [formula]
  rcases casesG g with h|h|h|h|h|h <;> subst g <;>
    norm_num [trial,dot,Q,ray,act,xyz,r,t,a,b,c,Equiv.swap_apply_def,Equiv.Perm.mul_apply] <;> ring

/-- Exact factorization including the singular parameter. -/
theorem gap (s : ℝ) (z : Plane) :
    packed s (trial 1 z) = ((s : ℂ)-1) • secant s z := by
  ext ⟨i,g⟩
  cases i <;> simp [packed,observed,batches,blind_row,secant]

/-- Half of the moving batch is removed by projection. -/
def normal (z : Plane) : EuclideanSpace ℂ (Bool × G) :=
  WithLp.toLp 2 fun p => (if p.1 then 2 else -2) * dot z (act p.2 (ray 1))

/-- The normal projection in the effective first variation. -/
theorem projected (z : Plane) :
    (range (packed 1))ᗮ.starProjection (secant 1 z) = normal z := by
  let U := range (packed 1)
  have n : normal z ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x,rfl⟩
    rw [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro g _
    simp [packed,normal,observed,batches]
  have m : secant 1 z - normal z ∈ U := by
    refine ⟨((2 : ℂ) • z,0,0),?_⟩
    ext ⟨i,g⟩
    cases i <;> simp [packed,normal,secant,observed,batches,formula,dot] <;> ring
  have e := U.starProjection_eq_self_iff.mpr m
  rw [map_sub,U.starProjection_apply_eq_zero_iff.mpr n,sub_zero] at e
  rw [Submodule.starProjection_orthogonal_val]
  change _ - U.starProjection _ = _
  rw [e]
  abel

/-- Continuity identifies the value at coincidence with the limiting secant. -/
theorem secant_continuous (z : Plane) : Continuous (fun s => secant s z) := by
  unfold secant
  apply (PiLp.continuous_toLp 2 (fun _ : Bool × G => ℂ)).comp
  apply continuous_pi
  intro p
  cases p with
  | mk i g => cases i <;> simp <;> fun_prop

/-- Squared gain of the projected derivative on the entire blind copy. -/
theorem normal_energy (z : Plane) :
    ‖normal z‖^2 = 48/5 * cost (trial 1 z) := by
  have h : ‖normal z‖^2 = data 1 ((2 : ℂ) • z,0,0) := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,data]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro g _
    have t : observe (batches 1) ((2 : ℂ) • z,0,0) i g = 2*dot z (act g (ray 1)) := by
      simp [observed,batches,formula,dot]
      ring
    rw [t]
    cases i <;> simp [normal]
  have e : mix 1 ((2 : ℂ) • z,0,0) = (2 : ℂ) • z := by simp [mix]
  have m : mass ((2 : ℂ) • z) = 4*mass z := by
    have a := scale_mass 2 z
    norm_num at a
    exact a
  rw [h,reduction,e,m,(trial_exact _ _).1]
  simp [show mass 0 = 0 by simp [mass,xyz,Fin.sum_univ_succ]]
  ring

end Incidence.Three.Design
