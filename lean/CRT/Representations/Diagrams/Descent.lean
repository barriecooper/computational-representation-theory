module

public import CRT.Representations.Diagrams.Syntax

/-! # A wire change propagates to whole diagrams

Surjectivity gives uniqueness on concrete arrows, independently of syntax.
-/

@[expose] public section
noncomputable section
namespace Incidence.Diagrams
open scoped TensorProduct
open TensorProduct
variable {k S I J W U : Type} [CommRing k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] {a b c d : Port}
  {M : Model k S I J W} {N : Model k S I J U} {q : W →ₗ[k] U}

/-- Intertwining on generators suffices at arbitrary arity. -/
theorem Respects.square (h : Respects M N q) (f : Term k S I J a b)
    (x : (power k W a).V) :
    wires q b (M.run f x) = N.run f (wires q a x) := by
  induction f with
  | ident => rfl
  | zero => exact map_zero _
  | add f g hf hg => simp only [Model.run, LinearMap.add_apply, map_add, hf, hg]
  | scale t f hf => simp only [Model.run, LinearMap.smul_apply, map_smul, hf]
  | seq f g hf hg => exact (hg _).trans (congrArg (N.run g) (hf x))
  | put v =>
    change q (x • M.state v) = x • N.state v
    rw [map_smul, h.state]
  | read j => exact h.unary j x
  | test i =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => exact h.form i x y
  | par f g hf hg =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [Model.run, wires, map_tmul, hf, hg]
  | swap =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  | pad => rfl
  | drop =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => exact map_smul _ x y
  | assoc =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      induction x using TensorProduct.inductionOn with
      | add x z hx hz => simp only [add_tmul, map_add, hx, hz]
      | tmul x z => rfl
  | back =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul y z => rfl

/-- Every tensor on the new boundary comes from the old boundary. -/
theorem wires_onto (hq : Function.Surjective q) (a : Port) :
    Function.Surjective (wires q a) := by
  induction a with
  | unit => exact fun x => ⟨x,rfl⟩
  | wire => exact hq
  | pair a b ha hb =>
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨u,rfl⟩ := ha x
      obtain ⟨v,rfl⟩ := hb y
      exact ⟨u ⊗ₜ[k] v,rfl⟩
    | add x y hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u+v,map_add _ _ _⟩

/-- The induced map is unique, so even different presentations of an old
arrow give the same new arrow. -/
theorem Respects.unique (h : Respects M N q) (hq : Function.Surjective q)
    (f : Term k S I J a b) (g : (power k U a).V →ₗ[k] (power k U b).V)
    (e : ∀ x, wires q b (M.run f x) = g (wires q a x)) : N.run f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := wires_onto hq a x
  exact (h.square f y).symm.trans (e y)

end Incidence.Diagrams
