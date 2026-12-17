module

public import CRT.Representations.Summands.ResidueProbe

/-! # The categorical radical from invertibility tests -/

@[expose] public section
noncomputable section
namespace Incidence.Probes
open CategoryTheory CategoryTheory.Preadditive MulOpposite
universe u
variable {C : Type u} [Category.{0} C] [Preadditive C]
  {W X Y Z : C}

def negligible (f : X ⟶ Y) := ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g)

theorem swap (a : X ⟶ Y) (b : Y ⟶ X) (h : IsIso (𝟙 Y - b ≫ a)) :
    IsIso (𝟙 X - a ≫ b) := by
  let d := 𝟙 Y - b ≫ a
  have : IsIso d := h
  have l : (𝟙 X - a ≫ b) ≫ a = a ≫ d := by simp [d,sub_comp,comp_sub]
  have r : b ≫ (𝟙 X - a ≫ b) = d ≫ b := by simp [d,sub_comp,comp_sub]
  refine ⟨𝟙 X + a ≫ inv d ≫ b,?_,?_⟩
  · rw [comp_add,Category.comp_id,← Category.assoc,l,Category.assoc,
      IsIso.hom_inv_id_assoc,sub_add_cancel]
  rw [add_comp,Category.id_comp,Category.assoc,Category.assoc,r,
    ← Category.assoc (inv d),IsIso.inv_hom_id,Category.id_comp,sub_add_cancel]

theorem negligible.pre {f : X ⟶ Y} (h : negligible f) (a : Z ⟶ X) :
    negligible (a ≫ f) := by
  intro g
  rw [Category.assoc]
  apply swap
  rw [Category.assoc]
  exact h _

theorem negligible.add {f g : X ⟶ Y} (h : negligible f) (l : negligible g) :
    negligible (f + g) := by
  intro a
  let d := 𝟙 X - f ≫ a
  have : IsIso d := h a
  have : IsIso (𝟙 X - g ≫ a ≫ inv d) := l _
  have e : 𝟙 X - (f + g) ≫ a = (𝟙 X - g ≫ a ≫ inv d) ≫ d := by
    rw [sub_comp,Category.id_comp,Category.assoc,Category.assoc,IsIso.inv_hom_id,
      Category.comp_id,add_comp,← sub_sub]
  rw [e]
  infer_instance

theorem Point.zero_iff (p : Point W) (f : W ⟶ X) :
    p.classOf X f = 0 ↔ negligible f := by
  constructor
  · intro h g
    have a : p.res (f ≫ g) = 0 := congrFun (congrArg Subtype.val h) g
    rw [p.unit,map_sub,p.one,a,sub_zero]
    exact one_ne_zero
  intro h
  apply Subtype.ext
  funext g
  change p.res (f ≫ g) = 0
  by_contra n
  obtain ⟨b,e⟩ := p.onto (p.res (f ≫ g))⁻¹
  have a := (p.unit _).mp (h (g ≫ b))
  rw [map_sub,p.one,← Category.assoc,p.mul,e,inv_mul_cancel₀ n,sub_self] at a
  exact a rfl

theorem Point.kills (p : Point W) (f : X ⟶ Y) :
    p.action f = 0 ↔ ∀ a : W ⟶ X, negligible (a ≫ f) := by
  constructor
  · intro e a
    rw [← p.zero_iff,← p.action_class,e]
    rfl
  intro h
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := p.surj X x
  rw [p.action_class,(p.zero_iff _).mpr (h a)]
  rfl

variable {T J : Type} {P : T → C} (p : ∀ i, Point (P i))

theorem kernel [Fintype J] (R : Resolution P X J) (f : X ⟶ Y) :
    (∀ i, (p i).action f = 0) ↔ negligible f := by
  constructor
  · intro h
    have a (s : Finset J) : negligible (∑ j ∈ s, R.row j ≫ R.col j ≫ f) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro g
        simp
        infer_instance
      | @insert j t hj ih =>
        rw [Finset.sum_insert hj]
        exact (((p (R.tag j)).kills f).mp (h _) (R.col j)).pre (R.row j) |>.add ih
    have b := a Finset.univ
    simp only [← Category.assoc,← sum_comp,R.total,Category.id_comp] at b
    exact b
  exact fun h i => ((p i).kills f).mpr h.pre

end Incidence.Probes
