module

public import CRT.Algebraic.Observation.SimpleColumns
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases

/-!
# The six coordinate permutations on the sum-zero plane

The first two coordinates parameterise the marked polynomial inputs.
`permute` checks this chart against the genuine coordinate action.
-/

@[expose] public section
noncomputable section
namespace Incidence.Three
open Representation
/-- Permutations act on the left, so coordinates read at the inverse. -/
abbrev G := Equiv.Perm (Fin 3)
/-- Two independent coordinates. -/
abbrev Plane := Fin 2 → ℂ
/-- Swap the first two coordinates. -/
abbrev a : G := Equiv.swap 0 1
/-- Swap the last two coordinates. -/
abbrev b : G := Equiv.swap 1 2
/-- Swap the outer coordinates. -/
abbrev c : G := Equiv.swap 0 2
/-- A three-cycle. -/
abbrev r : G := a*b
/-- Inverse three-cycle. -/
abbrev t : G := b*a

/-- Explicit enumeration for small character sums. -/
theorem group_list : (Finset.univ : Finset G) = {1,a,b,c,r,t} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm,Fintype.card_fin]
  decide

/-- Exhaustion by the three conjugacy types. -/
theorem casesG (g : G) : g = 1 ∨ g = a ∨ g = b ∨ g = c ∨ g = r ∨ g = t := by
  have h := Finset.mem_univ g
  simpa [group_list] using h

/-- Sum over the six distinct permutations. -/
theorem sumG (f : G → ℂ) : ∑ g, f g = f 1 + (f a + (f b + (f c + (f r + f t)))) := by
  rw [group_list, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- Complex value of the usual permutation sign. -/
def eps (g : G) : ℂ := ((Equiv.Perm.sign g : ℤ) : ℂ)

/-- Sign respects composition. -/
@[simp] theorem eps_mul (g h : G) : eps (g*h) = eps g * eps h := by simp [eps]
/-- The identity acts positively. -/
@[simp] theorem eps_one : eps 1 = 1 := by simp [eps]

/-- Values on transpositions. -/
theorem signs : eps a = -1 ∧ eps b = -1 ∧ eps c = -1 := by
  simp [eps,a,b,c,Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]

/-- Include the plane in three-space. -/
def xyz (v : Plane) : Fin 3 → ℂ := ![v 0,v 1,-v 0-v 1]

/-- Recover the first two coordinates after permuting the triple. -/
def act (g : G) (v : Plane) : Plane := ![xyz v (g⁻¹ 0),xyz v (g⁻¹ 1)]

/-- Both chart coordinates and the dependent third coordinate transform correctly. -/
theorem permute (g : G) (v : Plane) (j : Fin 3) :
    xyz (act g v) j = xyz v (g⁻¹ j) := by
  rcases casesG g with rfl|rfl|rfl|rfl|rfl|rfl <;> fin_cases j <;>
    norm_num [act,xyz,r,t,a,b,c,Equiv.swap_apply_def,Equiv.Perm.mul_apply] <;> ring

/-- The standard two-dimensional representation. -/
def standard : Representation ℂ G Plane where
  toFun g :=
    { toFun := act g
      map_add' := by
        have h (x y : Plane) (i) : xyz (x+y) i = xyz x i + xyz y i := by
          fin_cases i <;> simp [xyz] ; ring
        intro x y; funext i; fin_cases i <;> simp [act,h]
      map_smul' := by
        have h (d : ℂ) (x : Plane) (i) : xyz (d • x) i = d * xyz x i := by
          fin_cases i <;> simp [xyz] ; ring
        intro d x; funext i; fin_cases i <;> simp [act,h] }
  map_one' := by ext v i; fin_cases i <;> rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change act (g*h) v i = act g (act h v) i
    have u (j : Fin 3) : xyz v ((g*h)⁻¹ j) = xyz (act h v) (g⁻¹ j) := by
      rw [permute]; simp [Equiv.Perm.mul_apply]
    fin_cases i
    · exact u 0
    · exact u 1

/-- Any one-dimensional complex action is simple. -/
theorem line_simple (π : Representation ℂ G ℂ) : IsIrreducible π := by
  let _ : Nontrivial (Subrepresentation π) :=
    ⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩
  constructor
  intro p
  rcases eq_bot_or_eq_top p.toSubmodule with h|h
  · exact .inl (Subrepresentation.ext h)
  · exact .inr (Subrepresentation.ext h)

/-- The sign line. -/
def alternating : Representation ℂ G ℂ where
  toFun g := eps g • LinearMap.id
  map_one' := by simp; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    simp [mul_assoc,mul_left_comm]

/-- The constant line. -/
def constant : Representation ℂ G ℂ := Representation.trivial ℂ G ℂ

/-- The sign line has no proper nonzero subrepresentation. -/
instance : IsIrreducible alternating := line_simple _
/-- The trivial line is simple. -/
instance : IsIrreducible constant := line_simple _

private theorem has_axis (p : Subrepresentation standard) (v : Plane) (h : v ∈ p.toSubmodule)
    (e : v 0 + 2*v 1 ≠ 0) : (![0,1] : Plane) ∈ p.toSubmodule := by
  have u := p.toSubmodule.sub_mem h (p.apply_mem_toSubmodule b h)
  have g : v - standard b v = (v 0 + 2*v 1) • (![0,1] : Plane) := by
    change v - act b v = _
    funext j
    fin_cases j <;> norm_num [act,xyz,b,Equiv.swap_apply_def] ; ring
  rw [g] at u
  exact (p.toSubmodule.smul_mem_iff e).mp u

/-- A nonzero invariant subspace contains an axis by subtracting a
transposed vector, then the other by swapping. -/
instance : IsIrreducible standard := by
  let _ : Nontrivial (Subrepresentation standard) :=
    ⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule ℂ Plane) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩
  constructor
  intro p
  by_cases z : p.toSubmodule = ⊥
  · exact .inl (Subrepresentation.ext z)
  right
  obtain ⟨v,h,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have y : (![0,1] : Plane) ∈ p.toSubmodule := by
    by_cases e : v 0 + 2*v 1 = 0
    · apply has_axis p _ (p.apply_mem_toSubmodule a h)
      change v 1 + 2*v 0 ≠ 0
      intro f
      apply u
      funext i
      fin_cases i
      · change v 0 = 0
        linear_combination (2*f-e)/3
      · change v 1 = 0
        linear_combination (2*e-f)/3
    · exact has_axis p v h e
  have x : (![1,0] : Plane) ∈ p.toSubmodule := p.apply_mem_toSubmodule a y
  apply Subrepresentation.ext
  apply top_unique
  intro w _
  have e : w = w 0 • (![1,0] : Plane) + w 1 • (![0,1] : Plane) := by
    funext i; fin_cases i <;> simp
  rw [e]
  exact p.toSubmodule.add_mem (p.toSubmodule.smul_mem _ x) (p.toSubmodule.smul_mem _ y)

end Incidence.Three
