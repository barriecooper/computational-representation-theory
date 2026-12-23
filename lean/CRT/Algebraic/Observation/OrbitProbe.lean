module

public import CRT.Algebraic.Observation.CubicProgram
import Mathlib.Tactic.FinCases

/-!
# Actual orbit probes on the coefficient differential

`orbit` records all six group-labelled slots. `triples` records only
the distinct positions of each repeated-coordinate seed. Both maps
intertwine the coefficient action with relabelling of the measurements.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Representation

/-- A free seed with both cubics nonzero. -/
def good : Plane := ![1,2]
/-- A free seed whose symmetric cubic vanishes. -/
def control : Plane := ![0,1]

/-- The alternating and symmetric evaluations on both free seeds. -/
theorem values : D good = 20 ∧ P good = -6 ∧ D control = 2 ∧ P control = 0 := by
  norm_num [D,P,good,control]

/-- Transformation law on all seeds, including collisions. -/
theorem cubics (g : G) (v : Plane) :
    D (act g v) = eps g * D v ∧ P (act g v) = P v := by
  rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [r,t,eps_mul,eps_one,signs.1,signs.2.1,signs.2.2] <;>
    norm_num [D,P,act,xyz,a,b,c,Equiv.Perm.mul_apply,Equiv.swap_apply_def] <;>
    constructor <;> ring

/-- The input plane carries the group action in the specified order. -/
theorem act_mul (g h : G) (v : Plane) : act (g*h) v = act g (act h v) :=
  LinearMap.congr_fun (standard.map_mul g h) v

/-- Nonvanishing alternating value guarantees six distinct reading
locations. Their measured values can still repeat. -/
theorem free {v : Plane} (h : D v ≠ 0) : Function.Injective (fun g => act g v) := by
  have e : Function.Injective (xyz v) := by
    simp only [D,mul_ne_zero_iff,sub_ne_zero] at h
    intro i j f
    fin_cases i <;> fin_cases j <;> simp [xyz] at f ⊢ <;> grind
  intro g k u
  apply inv_injective
  apply Equiv.ext; intro i
  apply e
  change act g v = act k v at u
  rw [← permute,← permute,u]

/-- Location with the exceptional coordinate at j. -/
def repeated (s : ℂ) (j : Fin 3) : Plane :=
  fun i => if i.castSucc = j then -2*s else s

/-- Permuting a repeated-coordinate seed permutes its exceptional position. -/
theorem move (g : G) (s : ℂ) (j : Fin 3) :
    act g (repeated s j) = repeated s (g j) := by
  have h (i : Fin 3) : xyz (repeated s j) i = if i = j then -2*s else s := by
    fin_cases i <;> fin_cases j <;> norm_num [xyz,repeated] <;> ring
  funext i
  have u : act g (repeated s j) i = xyz (repeated s j) (g⁻¹ i.castSucc) := by
    fin_cases i <;> rfl
  rw [u,h,repeated]
  simp [Equiv.symm_apply_eq]

/-- At nonzero scale the three positions are distinct. -/
theorem positions {s : ℂ} (h : s ≠ 0) : Function.Injective (repeated s) := by
  intro i j e
  have x := congrFun e 0
  have y := congrFun e 1
  fin_cases i <;> fin_cases j <;> norm_num [repeated] at x y ⊢ <;>
    exfalso <;> apply h <;> first | linear_combination -x/3 | linear_combination x/3 | linear_combination -y/3 | linear_combination y/3

/-- The stabiliser consists exactly of permutations fixing the exception. -/
theorem stabilizer (g : G) {s : ℂ} (h : s ≠ 0) (j : Fin 3) :
    act g (repeated s j) = repeated s j ↔ g j = j := by
  rw [move,(positions h).eq_iff]

/-- Both repeated-coordinate orbits see only the symmetric value. -/
theorem repeated_values (s : ℂ) (j : Fin 3) :
    D (repeated s j) = 0 ∧ P (repeated s j) = -2*s^3 := by
  fin_cases j <;> norm_num [D,P,repeated] <;> ring_nf <;> simp

/-- All three locations are attained by the indicated seed. -/
theorem orbit_three (s : ℂ) (j : Fin 3) :
    act (Equiv.swap 2 j) (repeated s 2) = repeated s j := by
  rw [move,Equiv.swap_apply_left]

/-- The two triples at scales one and two are disjoint. -/
theorem disjoint (i j : Fin 3) : repeated 1 i ≠ repeated 2 j := by
  intro e
  have h := congrArg P e
  rw [(repeated_values _ _).2,(repeated_values _ _).2] at h
  norm_num at h

/-- Allow a constant as well as the two cubic coefficients. -/
def batch (v : Plane) : ℂ × ℂ × ℂ →ₗ[ℂ] G → ℂ :=
  LinearMap.pi fun g => readAt (act g v)

/-- The whole regular batch is determined by two scalar readings. -/
theorem batch_apply (v : Plane) (u : ℂ × ℂ × ℂ) (g : G) :
    batch v u g = u.1 + u.2.1 * (eps g * D v) + u.2.2 * P v := by
  change readAt (act g v) u = _
  rw [reading,(cubics g v).1,(cubics g v).2]

/-- Include only the D and P directions. -/
def pair := LinearMap.inr ℂ ℂ (ℂ × ℂ)

/-- Sign has the same value on the inverse permutation. -/
theorem inverse (g : G) : eps g⁻¹ = eps g := by
  have h : eps g * eps g = 1 := by
    rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [r,t,signs.1,signs.2.1,signs.2.2]
  calc
    _ = eps g⁻¹ * (eps g * eps g) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc,← eps_mul,inv_mul_cancel,eps_one,one_mul]

private theorem src (g : G) (u : ℂ × ℂ) :
    source g u = (eps g * u.1,u.2) := rfl

private theorem reg (g : G) (f : G → ℂ) (j : G) :
    regular g f j = f (g⁻¹*j) := rfl

private theorem dbl (g : G) (f : (Fin 3 → ℂ) × (Fin 3 → ℂ)) :
    double g f = ((fun j => f.1 (g⁻¹ j)),fun j => f.2 (g⁻¹ j)) := rfl

/-- Group-labelled measurements on the two-dimensional coefficient slice. -/
def orbit (v : Plane) : IntertwiningMap source regular where
  toLinearMap := (batch v).comp pair
  isIntertwining' g := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,pair,LinearMap.inr_apply]
    funext j
    rw [reg,src]
    rw [batch_apply,batch_apply,eps_mul,inverse]
    ring

/-- The two three-point batches on the enlarged slice. -/
def six : ℂ × ℂ × ℂ →ₗ[ℂ] (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (LinearMap.pi fun j => readAt (repeated 1 j)).prod
    (LinearMap.pi fun j => readAt (repeated 2 j))

/-- At either scale the entire triple is constant. -/
theorem flat (s : ℂ) (j : Fin 3) (u : ℂ × ℂ × ℂ) :
    readAt (repeated s j) u = u.1 + u.2.2 * (-2*s^3) := by
  rw [reading,(repeated_values _ _).1,(repeated_values _ _).2,mul_zero,add_zero]

/-- The double permutation representation acts on the six distinct probes. -/
def triples : IntertwiningMap source double where
  toLinearMap := six.comp pair
  isIntertwining' g := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,pair,LinearMap.inr_apply]
    rw [dbl,src]
    apply Prod.ext <;> funext j <;> simp only [six,LinearMap.prod_apply,Function.prod,LinearMap.pi_apply,flat]

end Incidence.Three
