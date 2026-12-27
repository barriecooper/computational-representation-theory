module

public import CRT.Boolean.Quadratic.Restriction

/-!
# Binary wedge covers

The span condition is over the ground field. Every generator can be
executed as one parallel gate, with the affine remainder free.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- Doubling any vector over the binary field gives zero. -/
theorem twice (x : V) : x+x = 0 := by
  simpa [add_smul] using congrArg (fun c : F => c • x) (CharTwo.add_self_eq_zero (1 : F))

omit [Module F V] in
/-- Exchanging the two increments preserves the polar table. -/
theorem symm_pol (f : V → F) (x y : V) : pol f x y = pol f y x := by
  change f (x+y) + f x + f y + f 0 = f (y+x) + f y + f x + f 0
  rw [add_comm x y]
  abel

theorem diag_pol (f : V → F) (x : V) : pol f x x = 0 := by
  change f (x+x) + f x + f x + f 0 = 0
  rw [twice, add_assoc (f 0), twice, add_zero, twice]

/-- Linear operands are free even before the first gate. -/
theorem affine_of_linear (l : Dual F V) : pol (⇑l) = 0 := by
  funext x y
  change l (x+y) + l x + l y + l 0 = 0
  rw [map_add, map_zero, add_zero, add_assoc, twice]

/-- A zero polar table leaves a linear form and the value at zero. -/
theorem affine_parts {f : V → F} (h : pol f = 0) :
    ∃ l : Dual F V, ∀ x, f x = l x + f 0 := by
  obtain ⟨l,e⟩ := linear_part (⊤ : Submodule F V) f (by simp [h])
  let i : V →ₗ[F] (⊤ : Submodule F V) := LinearMap.id.codRestrict _ (fun _ => mem_top)
  refine ⟨l.comp i, fun x => ?_⟩
  rw [LinearMap.comp_apply, e, add_assoc, twice, add_zero]
  rfl

/-- Exterior product in characteristic two, evaluated on two vectors. -/
def wedge (l r : Dual F V) (x y : V) := l x * r y + l y * r x

/-- Operand constants disappear under polarization of an affine product. -/
theorem wedge_product (l r : Dual F V) (c d : F) :
    pol (fun x => (l x+c)*(r x+d)) = wedge l r := by
  funext x y
  simp only [pol, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zero, zero_add, wedge]
  exact (show ∀ a b u v c d : F,
    (a+b+c)*(u+v+d)+(a+c)*(u+d)+(b+c)*(v+d)+c*d = a*v+b*u by decide) _ _ _ _ _ _

/-- A product of linear forms realizes its binary wedge. -/
theorem pol_mul (l r : Dual F V) : pol (⇑l * ⇑r) = wedge l r := by
  simpa [Pi.mul_def] using wedge_product l r 0 0

/-- A product of two linear forms has degree at most two. -/
theorem quad_mul (l r : Dual F V) : Quad (⇑l * ⇑r) := by
  rw [quad_iff, pol_mul]
  intros
  simp only [wedge, map_add, add_mul, mul_add]
  abel

/-- Ordered generators with repetition allowed, including zero for padding. -/
inductive Wedges : ℕ → Space V → Prop
  | nil : Wedges 0 ⊥
  | cons {n S} (prev : Wedges n S) (l r : Dual F V) :
      Wedges (n+1) (S ⊔ span F {wedge l r})

/-- Exact parallel cost equals the length of a wedge presentation. -/
theorem parallel_iff {n : ℕ} {S : Space V} : Trace true n S ↔ Wedges n S := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | gate _ f g _ _ flat ih =>
      obtain ⟨l,hl⟩ := affine_parts (flat rfl).1
      obtain ⟨r,hr⟩ := affine_parts (flat rfl).2
      have e : f*g = fun x => (l x+f 0)*(r x+g 0) := funext fun x =>
        congrArg₂ (· * ·) (hl x) (hr x)
      rw [push, e, wedge_product]
      exact .cons ih l r
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ l r ih =>
      have e := Trace.gate ih l r (by simp [affine_of_linear]) (by simp [affine_of_linear])
        (fun _ => ⟨affine_of_linear l, affine_of_linear r⟩)
      rw [push, pol_mul] at e
      exact e

/-- Exact feasibility at each cost, hence equal minima, for any output basis. -/
theorem cover_iff {ι : Type} (q : ι → V → F) (n : ℕ) :
    Computes true q n ↔ ∃ S, Wedges n S ∧ required q ≤ S := by
  simp only [Computes, parallel_iff]

end Incidence.BooleanQuadratic
