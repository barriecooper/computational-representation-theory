module

public import CRT.Algebraic.Observation.PlaneFeatures
import Mathlib.Tactic.FinCases

/-!
# Orbit constraints for three standard copies

Four permutations recover the complete two by two matrix of coefficients.
Its two columns separate on a free orbit. A repeated coordinate leaves
just one constraint per simple coordinate.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three.Design

/-- Diagonal action on the marked coefficients. -/
def action := standard.prod (standard.prod standard)

/-- The actual slice is invariant under simultaneous permutation. -/
theorem invariant (g : G) (v : Plane) (u : Coeff) :
    probe (act g v) (action g u) = probe v u := by
  rw [show action g u = (act g u.1,act g u.2.1,act g u.2.2) from rfl]
  rw [formula,formula]
  rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [r,t,act_mul] <;> norm_num [dot,W,Q,act,xyz,a,b,c,Equiv.Perm.mul_apply,Equiv.swap_apply_def] <;> ring

/-- The generic orbit sampler applied to the concrete J probes. -/
def observe {I : Type} (v : I → Plane) :=
  (Spectrum.samples action (fun i => probe (v i))).toLinearMap

/-- The row indexed by g is exactly evaluation at the moved point. -/
theorem observed {I : Type} (v : I → Plane) (u : Coeff) (i : I) (g : G) :
    observe v u i g = probe (act g (v i)) u := by
  rw [observe,Spectrum.samples_apply]
  have e := invariant g (v i) (action g⁻¹ u)
  have eq : action g (action g⁻¹ u) = u := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl
  rw [eq] at e
  rw [e]

/-- Matrix of the two scalar seed constraints on both simple coordinates. -/
def entry (v : Plane) (u : Coeff) (i j : Fin 2) :=
  (u.1 i + Q v * u.2.2 i)*v j + u.2.1 i * W v j

/-- The kernel test for a single complete orbit. -/
theorem rows (v : Plane) (u : Coeff) :
    (∀ g, probe (act g v) u = 0) ↔ ∀ i j, entry v u i j = 0 := by
  let F := fun g => probe (act g v) u
  let A := entry v u 0 0
  let B := entry v u 0 1
  let C := entry v u 1 0
  let E := entry v u 1 1
  have eqs : F 1 = 2*A+B+C+2*E ∧ F a = A+2*B+2*C+E ∧
      F b = A-B-C-2*E ∧ F c = -2*A-B-C+E ∧
      F r = -A-2*B+C-E ∧ F t = -A+B-2*C-E := by
    simp only [F,r,t,act_mul]
    norm_num [formula,A,B,C,E,entry,dot,W,Q,act,xyz,a,b,c,
      Equiv.Perm.mul_apply,Equiv.swap_apply_def]; repeat' first | constructor | ring
  obtain ⟨e,f,g,h,k,m⟩ := eqs
  constructor
  · intro z
    change ∀ j, F j = 0 at z
    rw [z] at e f g k
    intro i j
    fin_cases i <;> fin_cases j
    · change A = 0
      linear_combination (-e-g)/3
    · change B = 0
      linear_combination (e-f+k)/3
    · change C = 0
      linear_combination (-f-k)/3
    · change E = 0
      linear_combination (-e+f+g)/3
  intro z j
  change F j = 0
  rcases casesG j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [e,f,g,h,k,m,A,B,C,E,z] <;> ring


/-- In the free case the minor of the feature columns is D/3. -/
theorem minor (v : Plane) : v 0*W v 1-v 1*W v 0 = D v/3 := by
  unfold W Q D
  ring

/-- Two independent multiplicity rows per free orbit. -/
theorem free_rows {v : Plane} (d : D v ≠ 0) (u : Coeff) :
    (∀ i j, entry v u i j = 0) ↔
      u.2.1 = 0 ∧ ∀ i, u.1 i + Q v*u.2.2 i = 0 := by
  have n : v 0*W v 1-v 1*W v 0 ≠ 0 := by rw [minor]; exact div_ne_zero d (by norm_num)
  constructor
  · intro h
    unfold entry at h
    constructor
    · funext i
      change u.2.1 i = 0
      apply (mul_eq_zero.mp (show u.2.1 i*(v 0*W v 1-v 1*W v 0) = 0 from ?_)).resolve_right n
      linear_combination v 0*h i 1 - v 1*h i 0
    intro i
    apply (mul_eq_zero.mp (show (u.1 i + Q v*u.2.2 i)*(v 0*W v 1-v 1*W v 0) = 0 from ?_)).resolve_right n
    linear_combination W v 1*h i 0 - W v 0*h i 1
  rintro ⟨e,h⟩ i j
  simp [entry,e,h]

/-- Kernel of the actual family, retaining duplicate labels. -/
theorem vanish {I : Type} (v : I → Plane) (u : Coeff) :
    observe v u = 0 ↔ ∀ k i j, entry (v k) u i j = 0 := by
  simp only [funext_iff,Pi.zero_apply,observed,rows]

/-- A common quadratic value leaves a whole plane of blind directions. -/
theorem blind {I : Type} (v : I → Plane) (q : ℂ)
    (h : ∀ k, v k ≠ 0 → Q (v k) = q) (z : Plane) :
    observe v ((-q) • z,0,z) = 0 := by
  rw [vanish]
  intro k i j
  by_cases a : v k = 0
  · simp [entry,a]
  simp [entry,h k a]

/-- With one free seed, recovery requires and suffices to add a nonzero
point with a different quadratic value. -/
theorem select {I : Type} (v : I → Plane) (k : I) (d : D (v k) ≠ 0) :
    Function.Injective (observe v) ↔ ∃ l, v l ≠ 0 ∧ Q (v l) ≠ Q (v k) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h
    by_contra! e
    have z := h _ (blind v _ e ![1,0])
    simpa using congrArg (fun x : Coeff => x.2.2 0) z
  rintro ⟨l,a,b⟩ u z
  rw [vanish] at z
  obtain ⟨y,x⟩ := (free_rows d u).mp (z k)
  obtain ⟨j,n⟩ : ∃ j, v l j ≠ 0 := by
    by_contra! f
    exact a (funext f)
  have c : u.2.2 = 0 := by
    funext i
    have e := z l i j
    simp [entry,y,n] at e
    change u.2.2 i = 0
    apply (mul_eq_zero.mp (show (Q (v l)-Q (v k))*u.2.2 i = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr b)
    linear_combination e - x i
  have f : u.1 = 0 := by funext i; simpa [c] using x i
  exact Prod.ext f (Prod.ext y c)
end Incidence.Three.Design
