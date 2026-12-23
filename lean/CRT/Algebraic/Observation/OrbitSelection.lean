module

public import CRT.Algebraic.Observation.OrbitProbe
public import CRT.Algebraic.Observation.ThreeBound

/-!
# Selecting permitted orbits

Two evaluations separate parity. Across orbits the remaining problem
is interpolation in the symmetric seed value.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Module

/-- Subtract two actual readings to isolate the alternating coefficient. -/
theorem contrast (v : Plane) (u : ℂ × ℂ × ℂ) :
    batch v u 1 - batch v u a = 2*u.2.1*D v := by
  rw [batch_apply,batch_apply,eps_one,signs.1]
  ring

/-- Exact kernel on the enlarged slice, also for degenerate seeds. -/
theorem batch_zero (v : Plane) (u : ℂ × ℂ × ℂ) :
    batch v u = 0 ↔ u.2.1*D v = 0 ∧ u.1 + u.2.2*P v = 0 := by
  constructor
  · intro h
    have x := congrFun h 1
    have y := congrFun h a
    rw [batch_apply,eps_one,Pi.zero_apply] at x
    rw [batch_apply,signs.1,Pi.zero_apply] at y
    constructor
    · linear_combination (x-y)/2
    · linear_combination (x+y)/2
  · rintro ⟨e,f⟩
    funext j
    rw [batch_apply,Pi.zero_apply]
    linear_combination eps j * e + f

/-- Exact kernel on the original two slots. -/
theorem orbit_zero (v : Plane) (u : ℂ × ℂ) :
    (orbit v).toLinearMap u = 0 ↔ u.1*D v = 0 ∧ u.2*P v = 0 := by
  simp only [orbit,LinearMap.comp_apply,pair,LinearMap.inr_apply]
  simpa using batch_zero v (0,u)

/-- A single orbit suffices exactly when both restrictions survive. -/
theorem detects (v : Plane) :
    Function.Injective (orbit v).toLinearMap ↔ D v ≠ 0 ∧ P v ≠ 0 := by
  rw [injective_iff_map_eq_zero]
  simp only [orbit_zero]
  constructor
  · intro h
    constructor
    · intro e
      simpa using h (1,0) (by simp [e])
    · intro e
      simpa using h (0,1) (by simp [e])
  · rintro ⟨d,p⟩ ⟨x,y⟩
    simp [d,p,Prod.ext_iff]

/-- The two different scales separate the symmetric and constant slots. -/
theorem six_zero (u : ℂ × ℂ × ℂ) : six u = 0 ↔ u.1 = 0 ∧ u.2.2 = 0 := by
  constructor
  · intro h
    have x := congrFun (congrArg Prod.fst h) 0
    have y := congrFun (congrArg Prod.snd h) 0
    change readAt (repeated 1 0) u = 0 at x
    change readAt (repeated 2 0) u = 0 at y
    rw [flat] at x y
    constructor
    · linear_combination (8*x-y)/7
    · linear_combination (x-y)/14
  · rintro ⟨x,y⟩
    have h (s : ℂ) (j : Fin 3) : readAt (repeated s j) u = 0 := by simp [flat,x,y]
    exact Prod.ext (funext (h 1)) (funext (h 2))

/-- Only the alternating line is lost by the two triples. -/
theorem triples_zero (u : ℂ × ℂ) : triples.toLinearMap u = 0 ↔ u.2 = 0 := by
  simp only [triples,LinearMap.comp_apply,pair,LinearMap.inr_apply]
  simpa using six_zero (0,u)

/-- Collect complete batches, allowing any index set. -/
def family {I : Type} (v : I → Plane) := LinearMap.pi fun i => batch (v i)

private theorem zero_family {I : Type} (v : I → Plane) (u : ℂ × ℂ × ℂ) :
    family v u = 0 ↔ ∀ i, u.2.1*D (v i) = 0 ∧ u.1 + u.2.2*P (v i) = 0 := by
  rw [funext_iff]; simp only [family,LinearMap.pi_apply,Pi.zero_apply,batch_zero]

/-- One surviving sign restriction and two different symmetric values
are necessary and sufficient. The two witnesses may overlap. -/
theorem selection {I : Type} (v : I → Plane) :
    Function.Injective (family v) ↔
      (∃ i, D (v i) ≠ 0) ∧ ∃ i j, P (v i) ≠ P (v j) := by
  rw [injective_iff_map_eq_zero]
  simp only [zero_family]
  constructor
  · intro h
    have d : ∃ i, D (v i) ≠ 0 := by
      by_contra! e
      simpa using h (0,1,0) (by simp [e])
    refine ⟨d,?_⟩
    obtain ⟨i,_⟩ := d
    by_contra! e
    have z := h (-P (v i),0,1) (by intro j; simp [e j i])
    simpa using congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) z
  · rintro ⟨⟨k,d⟩,i,j,p⟩ ⟨x,y,z⟩ h
    have hy := (mul_eq_zero.mp (h k).1).resolve_right d
    have hz : z * (P (v i) - P (v j)) = 0 := by
      linear_combination (h i).2 - (h j).2
    have e := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr p)
    have hx := (h i).2
    change y = 0 at hy
    simp [e] at hx
    simp [hx,hy,e]

/-- Even an arbitrary single seed leaves a nonzero direction. -/
theorem insufficient (v : Plane) : ¬ Function.Injective (batch v) := by
  intro h
  rw [injective_iff_map_eq_zero] at h
  have z := h (-P v,0,1) (by simp [batch_zero])
  simpa using congrArg (fun x : ℂ × ℂ × ℂ => x.2.2) z

/-- Two distinct free orbits attain the minimum. -/
theorem two : Function.Injective (family (fun i : Bool => if i then good else control)) := by
  rw [selection]
  exact ⟨⟨true,by norm_num [values.1]⟩,true,false,by norm_num [values.2.1,values.2.2.2]⟩

/-- Independence already holds in the polynomial differential. -/
theorem independent : Function.Injective polynomial := by
  intro u w h
  apply two
  funext i g
  simp only [family,batch,LinearMap.pi_apply,readAt,LinearMap.comp_apply,h]

end Incidence.Three
