module

public import CRT.Examples.Representations.Unfolding.GainCycle

/-!
# Calibration and the boundary of second-order repair

Compare two row pencils with the same derivative. The indirect term
creates a response in one and destroys it in the other. A scalar active
first derivative shows why the zero-normal hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace Incidence.SecondCalibration
open LinearMap Budget Relative Filter
open GainCycle (Plane mat)
open scoped Topology

/-- Rank-one base with the second coordinate hidden. -/
def base := mat 1 0 0 0

/-- Exchange the two coordinates to first order. -/
def swap := mat 0 1 1 0

/-- Direct quadratic response on the hidden coordinate. -/
def direct (c : ℝ) := mat 0 0 0 c

/-- Fixed unit normal target. -/
def target : Plane := !₂[0,1]

private theorem first (x : ker base) : x.val 0 = 0 := by
  have e := congrArg (fun y : Plane => y 0) (LinearMap.mem_ker.mp x.property)
  simpa [base,mat] using e

private theorem tangency : ker base ≤ (range base).comap swap := by
  intro x hx
  have e : x 0 = 0 := first ⟨x,hx⟩
  refine ⟨!₂[x 1,0],?_⟩
  ext i
  fin_cases i <;> simp [base,swap,mat,e]

private theorem axis (r : ℝ) : (!₂[(0:ℝ),r] : Plane) ∈ (range base)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨x,rfl⟩
  simp [base,mat,PiLp.inner_apply,Fin.sum_univ_two]

/-- Projection gives the direct scalar minus one, including when c vanishes. -/
theorem scalar (c : ℝ) (x : ker base) :
    velocity base (corrected base swap (direct c)) x = !₂[0,(c-1)*x.val 1] := by
  let v : Plane := !₂[-x.val 1,0]
  have e : base v = -swap x.val := by
    ext i
    fin_cases i <;> simp [base,swap,mat,v,first x]
  rw [← compensation base swap _ tangency x v e]
  have d : direct c x.val + swap v = !₂[0,(c-1)*x.val 1] := by
    ext i
    fin_cases i <;> simp [direct,swap,v,mat]; ring
  rw [d,Submodule.starProjection_eq_self_iff.mpr (axis _)]

private theorem limit (c : ℝ) :
    Tendsto (fun t => value (mat 1 t t (c*t^2)) target (1/t^2)) (𝓝[≠] 0)
      (𝓝 (curve base (corrected base swap (direct c)) target 1)) := by
  have e (t : ℝ) : mat 1 t t (c*t^2) =
      jet base swap (fun _ => (direct c).toContinuousLinearMap) t := by
    ext x i
    change _ = base x i + t * swap x i + t^2 * direct c x i
    fin_cases i <;> simp [base,swap,direct,mat]; ring
  simp only [e]
  exact second_law _ _ _ _ _ _ tangency tendsto_const_nhds one_pos

/-- With no direct quadratic term radius one suffices for vanishing error. -/
theorem indirect :
    Tendsto (fun t => value (mat 1 t t 0) target (1/t^2)) (𝓝[≠] 0) (𝓝 0) := by
  have e : curve base (corrected base swap (direct 0)) target 1 = 0 := by
    unfold curve
    rw [Submodule.starProjection_eq_self_iff.mpr (show target ∈ (range base)ᗮ from axis 1),vanishes _ _ _ zero_le_one]
    let v : ker base := ⟨!₂[0,-1],by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [base,mat]⟩
    refine ⟨v,?_,?_⟩
    · change ‖v.val‖ ≤ 1
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,v]
    · rw [scalar]
      norm_num [v,target]
  simpa only [zero_mul,e] using limit 0

/-- The same derivative with direct coefficient one loses the whole response. -/
theorem cancelled :
    Tendsto (fun t => value (mat 1 t t (t^2)) target (1/t^2)) (𝓝[≠] 0) (𝓝 1) := by
  have e : curve base (corrected base swap (direct 1)) target 1 = 1 := by
    unfold curve value
    rw [scalar,Submodule.starProjection_eq_self_iff.mpr (show target ∈ (range base)ᗮ from axis 1)]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,target]
  simpa only [one_mul,e] using limit 1

/-- Outside tangency the family t times identity already repairs one
exactly for small nonzero t, whereas the zero quadratic map predicts one. -/
theorem outside :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), value (t • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) 1 (1/t^2) = 0) ∧
    curve (0 : ℝ →ₗ[ℝ] ℝ) 0 1 1 = 1 := by
  constructor
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [self_mem_nhdsWithin,ht.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)]
      with t (ne : t ≠ 0) b
    rw [vanishes _ _ _ (by positivity)]
    refine ⟨t⁻¹,?_,mul_inv_cancel₀ ne⟩
    rw [Real.norm_eq_abs,abs_inv,one_div,inv_le_inv₀ (abs_pos.mpr ne) (sq_pos_of_ne_zero ne),
      ← sq_abs]
    nlinarith [abs_nonneg t]
  · simp [curve,value,velocity,Submodule.starProjection_eq_self_iff.mpr
      (show (1 : ℝ) ∈ (⊤ : Submodule ℝ ℝ) from trivial)]

end Incidence.SecondCalibration
