module

public import CRT.Boolean.Quadratic.TailLift
public import CRT.Boolean.Quadratic.Transport
public import CRT.Boolean.Quadratic.Polarization

/-! # Recovering the quadratic ambiguity of a zero region

When two independent new affine bits are introduced, removing their
joint one-cell hides exactly one quadratic coefficient. Earlier raw
products may be entirely different from the actual stored products.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V] {D : Set V} {S : Space V} {m : ℕ}

/-- Keep three cells of a pair of affine operands. -/
def region (D : Set V) (l r : Dual F V) (c d : F) :=
  {x ∈ D | (l x+c)*(r x+d) = 0}

/-- Translation directions preserving D, with independent operand increments. -/
structure Axes (D : Set V) (l r : Dual F V) (a b : V) : Prop where
  /-- Move the first bit. -/
  left : ∀ x ∈ D, x+a ∈ D
  /-- Move the second bit. -/
  right : ∀ x ∈ D, x+b ∈ D
  /-- First axis. -/
  first : l a = 1 ∧ r a = 0
  /-- Second axis. -/
  second : l b = 0 ∧ r b = 1

variable {l r : Dual F V} {a b : V} {c d : F}

/-- Four-corner interpolation of the single missing cell. -/
theorem Axes.repair (h : Axes D l r a b) {q : V → F} (k : Quad q)
    (zero : ∀ x ∈ region D l r c d, q x = 0) :
    ∀ x ∈ D, q x = pol q a b * ((l x+c)*(r x+d)) := by
  intro x hx
  by_cases z : (l x+c)*(r x+d) = 0
  · rw [zero x ⟨hx,z⟩,z,mul_zero]
  have t : ∀ u v : F, u*v ≠ 0 → u=1 ∧ v=1 := by decide
  obtain ⟨i,j⟩ := t _ _ z
  have u : l (x+a)+c = 0 := by rw [map_add,h.first.1,add_right_comm,i,twice]
  have v : r (x+b)+d = 0 := by rw [map_add,h.second.2,add_right_comm,j,twice]
  have e := pullback k x LinearMap.id a b
  change q (a+b+x) + q (a+x) + q (b+x) + q (0+x) = pol q a b at e
  rw [show a+b+x = x+a+b by abel,add_comm a x,add_comm b x,zero_add,
    zero (x+a+b) ⟨h.right _ (h.left _ hx),by rw [map_add,h.second.1,add_zero,u,zero_mul]⟩,
    zero (x+a) ⟨h.left _ hx,by rw [u,zero_mul]⟩,
    zero (x+b) ⟨h.right _ hx,by rw [v,mul_zero]⟩,zero_add,zero_add,zero_add] at e
  rw [e,i,j,mul_one,mul_one]

/-- The empty prefix loses no information. -/
theorem emptyWindow : Window (⊥ : Space V) Set.univ 0 := by
  refine ⟨fun f m => ⟨f,m,fun _ _ => rfl⟩,⊥,.nil,?_⟩
  intro f _ h
  rw [show f = 0 from funext fun x => h x trivial,map_zero]
  exact zero_mem _

/-- Enlarge the error bank and preserve free readout on the smaller
region. The actual new product need only vanish there. -/
theorem Window.extend (w : Window S D m) (h : Axes D l r a b)
    {p : V → F} (z : ∀ x ∈ region D l r c d, p x = 0) :
    Window (push S p) (region D l r c d) (m+1) := by
  obtain ⟨B,t,cov⟩ := w.cover
  refine ⟨?_,_,t.cons l r,?_⟩
  · intro f m
    obtain ⟨g,i,u,rfl⟩ := (readout _ _ _).mp m
    obtain ⟨v,j,e⟩ := w.free g i
    exact ⟨v,j,fun x hx => by rw [Pi.add_apply,Pi.smul_apply,z x hx,smul_zero,add_zero,e hx.1]⟩
  intro q k zero
  let p' := fun x => (l x+c)*(r x+d)
  let u := pol q a b
  have e : pol p' = wedge l r := wedge_product _ _ _ _
  have low : Quad (u • p') := by
    rw [quad_iff,map_smul,e]
    intro x y z
    simp only [Pi.smul_apply,wedge,map_add,add_mul,mul_add,smul_add]
    abel
  have i := cov (q+u • p') (k.add low) (fun x hx => by
    rw [Pi.add_apply,Pi.smul_apply,h.repair k zero x hx]
    exact twice _)
  rw [map_add,map_smul,e] at i
  exact mem_sup.mpr ⟨_,i,_,mem_span_singleton.mpr ⟨u,rfl⟩,by rw [add_assoc,twice,add_zero]⟩

end Incidence.BooleanQuadratic.Pairs
