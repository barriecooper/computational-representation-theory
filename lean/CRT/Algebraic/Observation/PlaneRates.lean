module

public import CRT.Algebraic.Observation.PlaneEnergy

/-!
# Two-sided bounds for the actual labelled differential
An adjugate bound and a moving trial plane agree to leading order.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module Filter Topology

/-- Ambient coefficient energy. -/
def cost (u : Coeff) := mass u.1 + mass u.2.1 + mass u.2.2

/-- Two batches including both copies at coincidence. -/
def batches (s : ℝ) : Bool → Plane := fun i => if i then ray s else ray 1

/-- Squared data norm with no averaging. -/
def data (s : ℝ) (u : Coeff) := ∑ i, ∑ g, ‖observe (batches s) u i g‖^2

/-- Exact reduction of twelve labelled readings. -/
theorem reduction (s : ℝ) (u : Coeff) :
    data s u = 6*mass (mix 1 u) + 6*s^2*mass (mix s u) + 2*(1+s^4)*mass u.2.1 := by
  have e (i : Bool) (z : ℝ) (h : batches s i = ray z) :
      ∑ g, ‖observe (batches s) u i g‖^2 =
        6*z^2*mass (mix z u) + 2*z^4*mass u.2.1 := by
    simp_rw [observed,h]
    simpa only [observed] using ray_energy z u
  rw [data,Fintype.sum_bool,e true s rfl,e false 1 rfl]
  ring

/-- Unscaled determinant. -/
def det (s : ℝ) := 2*s*(s^2-1)

/-- Trace bound enlarged only if necessary for the middle channel. -/
def cap (s : ℝ) := max (1+s^2+4*(1+s^6)) (3*(det s)^2)

private theorem coordinate (s : ℝ) (x z : ℂ) :
    det s ^ 2 * (‖x‖^2 + ‖z‖^2) ≤
      cap s * (‖x+2*z‖^2+s^2*‖x+2*(s : ℂ)^2*z‖^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let y := x+2*z
  let w := x+2*(s : ℂ)^2*z
  have e : (1+s^2+4*(1+s^6)) * (‖y‖^2+s^2*‖w‖^2) =
      det s ^ 2 * (‖x‖^2 + ‖z‖^2) +
        (‖y+(s : ℂ)^2*w‖^2 + ‖2*y+2*(s : ℂ)^4*w‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [det,y,w,pow_succ,pow_two]
    ring
  exact e.symm ▸ le_add_of_nonneg_right (by positivity)

private theorem coord_mix (s : ℝ) (u : Coeff) (i : Fin 3) :
    xyz (mix s u) i = xyz u.1 i + 2*(s : ℂ)^2*xyz u.2.2 i := by
  fin_cases i <;> simp [mix,xyz]; ring

/-- Uniform lower certificate on the whole complex slice. -/
theorem floor_bound (s : ℝ) (u : Coeff) :
    6*det s^2*cost u ≤ cap s * data s u := by
  have e : det s^2 * (mass u.1 + mass u.2.2) ≤
      cap s * (mass (mix 1 u) + s^2*mass (mix s u)) := by
    simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib,coord_mix,Complex.ofReal_one,
      one_pow,mul_one]
    exact Finset.sum_le_sum fun i _ => coordinate s _ _
  have t : 3*det s^2 ≤ cap s := le_max_right _ _
  have z : 0 ≤ mass u.2.1 := by unfold mass; positivity
  rw [cost,reduction]
  have w : 0 ≤ cap s := le_trans (by positivity) t
  linarith [mul_le_mul_of_nonneg_right t z,
    mul_nonneg (mul_nonneg w (show 0 ≤ s^4 by positivity)) z]

/-- Moving trial copy, limiting to the entire blind plane. -/
def trial (s : ℝ) (z : Plane) : Coeff := ((-2*(s : ℂ)) • z,0,z)

/-- Scalar energy in the inherited metric. -/
theorem scale_mass (s : ℝ) (z : Plane) :
    mass ((s : ℂ) • z) = s^2 * mass z := by
  have e (i) : xyz ((s : ℂ) • z) i = (s : ℂ) * xyz z i := by
    fin_cases i <;> simp [xyz]; ring
  simp only [mass,e,norm_mul,mul_pow,Finset.mul_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- The correction in the first coordinate cancels the range component. -/
theorem trial_exact (s : ℝ) (z : Plane) :
    cost (trial s z) = (1+4*s^2)*mass z ∧
    data s (trial s z) = 24*(s-1)^2*(1+s^4)*mass z := by
  have e (w : ℝ) : mix w (trial s z) = ((↑(2*w^2-2*s : ℝ) : ℂ)) • z := by
    funext i
    simp [mix,trial]
    ring
  have m : mass 0 = 0 := by simp [mass,xyz,Fin.sum_univ_succ]
  have a : mass (trial s z).1 = (-2*s)^2 * mass z := by
    simpa only [trial,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat] using scale_mass (-2*s) z
  rw [reduction,e,e,scale_mass,scale_mass,cost,a]
  simp only [trial,m]
  constructor <;> ring

/-- Squared least gain as the infimum of actual Rayleigh quotients. -/
def bottom (s : ℝ) := sInf {q : ℝ | ∃ u, 0 < cost u ∧ data s u / cost u = q}

private theorem cap_pos (s : ℝ) : 0 < cap s :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Certificates at any scale, including coincidence. -/
theorem squeeze (s : ℝ) :
    6*det s^2/cap s ≤ bottom s ∧ bottom s ≤ 24*(s-1)^2*(1+s^4)/(1+4*s^2) := by
  have z : 0 < mass (ray 1) := by norm_num [mass,ray,xyz,Fin.sum_univ_succ]
  have p : 0 < cost (trial s (ray 1)) := by rw [(trial_exact _ _).1]; positivity
  have lb (u : Coeff) (h : 0 < cost u) :
      6*det s^2/cap s ≤ data s u / cost u := by
    rw [div_le_div_iff₀ (cap_pos s) h,mul_comm (data s u)]
    exact floor_bound _ _
  constructor
  · exact le_csInf ⟨_,_,p,rfl⟩ fun _ ⟨u,h,e⟩ => e ▸ lb u h
  · apply csInf_le
    · exact ⟨_,fun _ ⟨u,h,e⟩ => e ▸ lb u h⟩
    · refine ⟨_,p,?_⟩
      rw [(trial_exact _ _).1,(trial_exact _ _).2,mul_div_mul_right _ _ z.ne']

/-- Both bounds converge to the same corrected constant. -/
theorem rate : Tendsto (fun s => bottom s / (s-1)^2) (𝓝[≠] 1) (𝓝 (48/5)) := by
  have l : Continuous (fun s => 24*s^2*(s+1)^2/cap s) := by
    apply Continuous.div (by fun_prop) (by unfold cap det; fun_prop)
    exact fun s => (cap_pos s).ne'
  have v : Continuous (fun s : ℝ => 24*(1+s^4)/(1+4*s^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s; positivity
  have l' := l.continuousAt (x := 1) |>.continuousWithinAt (s := {1}ᶜ)
  have v' := v.continuousAt (x := 1) |>.continuousWithinAt (s := {1}ᶜ)
  unfold ContinuousWithinAt at l' v'
  norm_num [cap,det] at l' v'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l' v'
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have k := (div_le_iff₀ (cap_pos s)).mp (squeeze s).1
    change _ / cap s ≤ _
    rw [div_le_div_iff₀ (cap_pos s) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs))]
    unfold det at k
    linarith
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have k := (le_div_iff₀ (by positivity : 0 < 1+4*s^2)).mp (squeeze s).2
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)) (by positivity)]
    linarith

/-- Equal cost designs separated by a squared gain threshold of one. -/
theorem decision : bottom (101/100) < 1 ∧ 1 < bottom 2 := by
  constructor
  · exact lt_of_le_of_lt (squeeze _).2 (by norm_num)
  · exact lt_of_lt_of_le (by norm_num [det,cap]) (squeeze 2).1

end Incidence.Three.Design
