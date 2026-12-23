module

public import CRT.Algebraic.Observation.PlaneRows

/-!
# Selecting orbits at a marked standard slice

A free orbit identifies two combinations and leaves the last plane
undetermined. Repeated coordinates instead evaluate one quadratic in
the scale parameter on each simple coordinate.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design
open Module Representation

/-- Dimensions of the coefficient slice and each invisible copy. -/
theorem dims : finrank ℂ Plane = 2 ∧ finrank ℂ Coeff = 6 := by
  simp [Plane,Coeff,finrank_prod]

/-- A common quadratic value gives rank four even with arbitrarily many
labels, provided one seed is free. -/
theorem four {I : Type} (v : I → Plane) (k : I) (d : D (v k) ≠ 0)
    (h : ∀ l, v l ≠ 0 → Q (v l) = Q (v k)) :
    finrank ℂ (observe v).range = 4 := by
  let T := observe v
  let p : T.ker →ₗ[ℂ] Plane := (LinearMap.snd ℂ Plane Plane).comp
    ((LinearMap.snd ℂ Plane (Plane × Plane)).comp T.ker.subtype)
  have bij : Function.Bijective p := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro u z
      change u.val.2.2 = 0 at z
      obtain ⟨e,x⟩ := (free_rows d u.val).mp (((vanish v _).mp u.property) k)
      have f : u.val.1 = 0 := by funext i; simpa [z] using x i
      exact Subtype.ext (Prod.ext f (Prod.ext e z))
    intro z
    exact ⟨⟨_,blind v _ h z⟩,rfl⟩
  have a := T.finrank_range_add_finrank_ker
  rw [(LinearEquiv.ofBijective p bij).finrank_eq,dims.1,dims.2] at a
  change finrank ℂ T.range = 4
  omega

/-- The two disjoint free examples with the same Q fail together. -/
theorem opposite :
    finrank ℂ (observe (fun i : Bool => if i then good else -good)).range = 4 := by
  apply four _ true
  · norm_num [values.1]
  intro i _
  cases i <;> norm_num [Q,good]

/-- Changing the second free orbit restores injectivity. -/
theorem success : Function.Injective
    (observe (fun i : Bool => if i then good else control)) := by
  rw [select _ true (by norm_num [values.1])]
  refine ⟨false,?_,by norm_num [Q,good,control]⟩
  intro e
  simpa [control] using congrFun e 1

/-- A successful design certifies independence before evaluation. -/
theorem independent : Function.Injective ((ProductWitnessTangent.J witness).comp slice) := by
  intro u w e
  apply success
  funext i g
  rw [observed,observed]
  change ProductWitnessTangent.J witness (slice u) =
    ProductWitnessTangent.J witness (slice w) at e
  simp only [probe,LinearMap.comp_apply,e]

/-- The triple constraint includes its scale factor so zero imposes none. -/
theorem triple (s : ℂ) (u : Coeff) :
    (∀ i j, entry ![s,s] u i j = 0) ↔
      ∀ i, s*(u.1 i-s*u.2.1 i+6*s^2*u.2.2 i) = 0 := by
  have e (i j : Fin 2) : entry ![s,s] u i j =
      s*(u.1 i-s*u.2.1 i+6*s^2*u.2.2 i) := by
    fin_cases j <;> simp [entry,W,Q] <;> ring
  simp only [e,forall_const]


/-- Vandermonde recovery for any pool containing three different
nonzero scales. Extra labels and zero points do not affect sufficiency. -/
theorem interpolate {I : Type} (s : I → ℂ) (i j k : I)
    (a : s i ≠ 0) (b : s j ≠ 0) (c : s k ≠ 0)
    (d : s i ≠ s j) (e : s i ≠ s k) (f : s j ≠ s k) :
    Function.Injective (observe (fun l => ![s l,s l])) := by
  rw [injective_iff_map_eq_zero]
  intro u h
  rw [vanish] at h
  have row (l : I) (n : s l ≠ 0) (m : Fin 2) :=
    (mul_eq_zero.mp ((triple (s l) u).mp (h l) m)).resolve_left n
  have slope (l : I) (n : s l ≠ 0) (p : s i ≠ s l) (m : Fin 2) :
      u.2.1 m - 6*(s i+s l)*u.2.2 m = 0 := by
    apply (mul_eq_zero.mp (show (s i-s l)*(u.2.1 m-6*(s i+s l)*u.2.2 m) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr p)
    linear_combination row l n m - row i a m
  have z : u.2.2 = 0 := by
    funext m
    change u.2.2 m = 0
    apply (mul_eq_zero.mp (show (s j-s k)*u.2.2 m = 0 from ?_)).resolve_left (sub_ne_zero.mpr f)
    linear_combination (slope k c e m - slope j b d m)/6
  have y : u.2.1 = 0 := by funext m; simpa [z] using slope j b d m
  have x : u.1 = 0 := by funext m; simpa [z,y] using row i a m
  exact Prod.ext x (Prod.ext y z)

/-- A quadratic with two prescribed roots witnesses failure on any
pool supported on those two scales and zero. -/
theorem two_scales {I : Type} (s : I → ℂ) (x y : ℂ)
    (h : ∀ i, s i = 0 ∨ s i = x ∨ s i = y) :
    ¬ Function.Injective (observe (fun l => ![s l,s l])) := by
  rw [injective_iff_map_eq_zero]
  intro inj
  let u : Coeff := (fun _ => 6*x*y,fun _ => 6*(x+y),fun _ => 1)
  have e : observe (fun l => ![s l,s l]) u = 0 := by
    rw [vanish]
    intro i
    apply (triple (s i) u).mpr
    intro m
    rcases h i with a|a|a <;> rw [a] <;> dsimp [u] <;> ring
  simpa [u] using congrArg (fun w : Coeff => w.2.2 0) (inj u e)
end Incidence.Three.Design
