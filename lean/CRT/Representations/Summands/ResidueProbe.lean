module

public import CRT.Representations.Summands.Probes
public import Mathlib.Algebra.Module.Opposite

/-! # Residue multiplicity as a right vector space -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive MulOpposite
universe u
variable {C : Type u} [Category.{0} C] [Preadditive C]
  {W X Y Z : C}

/-- Composition is written in diagram order, multiplication in operator order. -/
structure Point (W : C) where
  D : Type
  [division : DivisionRing D]
  res : (W ⟶ W) →+ D
  one : res (𝟙 W) = 1
  mul : ∀ a b, res (a ≫ b) = res b * res a
  onto : Function.Surjective res
  unit : ∀ a, IsIso a ↔ res a ≠ 0

attribute [instance] Point.division

namespace Point
variable (p : Point W)

def test (X : C) : (W ⟶ X) →+ ((X ⟶ W) → p.D) where
  toFun f g := p.res (f ≫ g)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem pre (a : W ⟶ W) (f : W ⟶ X) :
    p.test X (a ≫ f) = op (p.res a) • p.test X f := by
  funext g
  change p.res ((a ≫ f) ≫ g) = p.res (f ≫ g) * p.res a
  rw [Category.assoc,p.mul]

def space (X : C) : Submodule p.Dᵐᵒᵖ ((X ⟶ W) → p.D) where
  carrier := Set.range (p.test X)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨_,map_add _ f g⟩
  smul_mem' := by
    rintro c _ ⟨f,rfl⟩
    obtain ⟨a,e⟩ := p.onto c.unop
    exact ⟨a ≫ f,by rw [pre,e,op_unop]⟩

def classOf (X : C) : (W ⟶ X) →+ p.space X :=
  (p.test X).codRestrict (p.space X).toAddSubmonoid fun f => ⟨f,rfl⟩

theorem surj (X : C) : Function.Surjective (p.classOf X) := by
  rintro ⟨u,f,rfl⟩
  exact ⟨f,rfl⟩

theorem class_pre (a : W ⟶ W) (f : W ⟶ X) :
    p.classOf X (a ≫ f) = op (p.res a) • p.classOf X f := Subtype.ext (p.pre a f)

def action (h : X ⟶ Y) : p.space X →ₗ[p.Dᵐᵒᵖ] p.space Y where
  toFun u := ⟨fun g => u.val (h ≫ g),by
    obtain ⟨f,rfl⟩ := p.surj X u
    refine ⟨f ≫ h,?_⟩
    funext g
    exact congrArg p.res (Category.assoc f h g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem action_class (h : X ⟶ Y) (f : W ⟶ X) :
    p.action h (p.classOf X f) = p.classOf Y (f ≫ h) :=
  Subtype.ext (funext fun g => congrArg p.res (Category.assoc f h g).symm)

theorem identity (X : C) : p.action (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := p.surj X x
  rw [action_class,Category.comp_id]
  rfl

theorem compose (a : X ⟶ Y) (b : Y ⟶ Z) :
    p.action (a ≫ b) = (p.action b).comp (p.action a) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := p.surj X x
  rw [LinearMap.comp_apply,action_class,action_class,action_class,Category.assoc]

end Point
end Incidence.Probes
