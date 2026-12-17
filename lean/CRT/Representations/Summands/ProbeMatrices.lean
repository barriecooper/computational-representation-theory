module

public import CRT.Representations.Summands.ProbeRadical

/-! # All matrices of residue-linear maps lift, uniquely modulo the radical -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive MulOpposite
universe u
variable {C : Type u} [Category.{0} C] [Preadditive C]
  {W X Y Z : C}

variable {T J : Type} {P : T → C} (p : ∀ i, Point (P i))

abbrev Matrices (X Y : C) := ∀ i, (p i).space X →ₗ[(p i).Dᵐᵒᵖ] (p i).space Y

def matrices (X Y : C) : (X ⟶ Y) →+ Matrices p X Y where
  toFun f i := (p i).action f
  map_zero' := by
    funext i
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := (p i).surj X u
    rw [Point.action_class,Limits.comp_zero,map_zero]
    rfl
  map_add' f g := by
    funext i
    apply LinearMap.ext
    intro u
    obtain ⟨x,rfl⟩ := (p i).surj X u
    change (p i).action (f + g) _ = (p i).action f _ + (p i).action g _
    rw [Point.action_class,Point.action_class,Point.action_class,comp_add,map_add]

def Separated (P : T → C) := ∀ i j, i ≠ j → ∀ a : P i ⟶ P j, negligible a

theorem negligible.post {f : X ⟶ Y} (h : negligible f) (a : Y ⟶ Z) :
    negligible (f ≫ a) := by
  intro g
  rw [Category.assoc]
  exact h _

theorem commute (sep : Separated P) (m : Matrices p X Y)
    (i j : T) (a : P i ⟶ P j) (f : P j ⟶ X) (g : P j ⟶ Y)
    (e : (p j).classOf Y g = m j ((p j).classOf X f)) :
    (p i).classOf Y (a ≫ g) = m i ((p i).classOf X (a ≫ f)) := by
  by_cases h : i = j
  · subst j
    rw [Point.class_pre,Point.class_pre,e,map_smul]
  rw [((p i).zero_iff _).mpr ((sep i j h a).post g),
    ((p i).zero_iff _).mpr ((sep i j h a).post f),map_zero]

variable [Fintype J] (R : Resolution P X J)

include R in
theorem full (sep : Separated P) : Function.Surjective (matrices p X Y) := by
  intro m
  choose g hg using fun j => (p (R.tag j)).surj Y (m _ ((p _).classOf X (R.col j)))
  refine ⟨∑ j, R.row j ≫ g j,?_⟩
  funext i
  apply LinearMap.ext
  intro u
  obtain ⟨f,rfl⟩ := (p i).surj X u
  have e : ∑ j, (f ≫ R.row j) ≫ R.col j = f := by
    simp only [Category.assoc,← comp_sum,R.total,Category.comp_id]
  change (p i).action _ _ = _
  rw [Point.action_class,comp_sum,map_sum]
  calc
    _ = m i ((p i).classOf X (∑ j, (f ≫ R.row j) ≫ R.col j)) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Category.assoc]
      exact commute p sep m i _ _ _ _ (hg j)
    _ = _ := by rw [e]

include R in
theorem matrix_kernel (f : X ⟶ Y) :
    f ∈ (matrices p X Y).ker ↔ negligible f := by
  rw [AddMonoidHom.mem_ker,funext_iff]
  exact kernel p R f

end Incidence.Probes
