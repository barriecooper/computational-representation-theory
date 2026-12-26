module

public import CRT.Algebraic.Observation.PlaneDesign
public import CRT.Algebraic.Observation.MetricColumns

/-!
# Ambient energy of the marked five-product differential
The full permutation labels are retained even for coincident batches.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design

/-- Scale the marked seed along its real ray. -/
def ray (s : ℝ) : Plane := ![0,s]

/-- The inherited plane metric counts the third coordinate. -/
def mass (x : Plane) := ∑ i, ‖xyz x i‖^2

/-- Linear and cubic features have the same angular dependence. -/
def mix (s : ℝ) (u : Coeff) : Plane := u.1 + (2*(s : ℂ)^2) • u.2.2

private theorem row (s : ℝ) (u : Coeff) (g : G) :
    probe (act g (ray s)) u =
      dot (mix s u) (act g (ray s)) + dot u.2.1 (W (act g (ray s))) := by
  rw [formula]
  have e : Q (act g (ray s)) = 2*(s : ℂ)^2 := by
    rcases casesG g with h|h|h|h|h|h <;> subst g <;>
      norm_num [Q,ray,act,xyz,r,t,a,b,c,Equiv.swap_apply_def,Equiv.Perm.mul_apply] <;> ring
  rw [e]
  simp [mix,dot]
  ring

set_option maxHeartbeats 2400000 in
private theorem angular (s : ℝ) (x y : Plane) :
    ∑ g : G, ‖dot x (act g (ray s)) + dot y (W (act g (ray s)))‖^2 =
      6*s^2*mass x + 2*s^4*mass y := by
  rw [group_list, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [mass,Fin.sum_univ_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num [dot,W,Q,ray,act,xyz,r,t,a,b,c,Equiv.swap_apply_def,Equiv.Perm.mul_apply,pow_two,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  ring

/-- Direct energy identity on actual observations. -/
theorem ray_energy (s : ℝ) (u : Coeff) :
    ∑ g, ‖observe (fun _ : Unit => ray s) u () g‖^2 =
      6*s^2*mass (mix s u) + 2*s^4*mass u.2.1 := by
  simp_rw [observed,row]
  exact angular _ _ _

end Incidence.Three.Design
