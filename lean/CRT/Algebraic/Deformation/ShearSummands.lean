module

public import CRT.Algebraic.Deformation.ShearDefect
public import CRT.Representations.Summands.Multiplicity

/-! # The two composition factors of the shear are not summands -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Shear
open Summands LinearMap Module

abbrev line : Rep Unit := ⟨ℂ,fun _ => 0⟩
abbrev block : Rep Unit := ⟨Pair,fun _ => shift⟩

def bottom : Hom line block := ⟨LinearMap.inr ℂ ℂ ℂ,fun _ _ => rfl⟩
def head : Hom block line := ⟨left,fun _ _ => rfl⟩

theorem nonscalar : shift ∈ Hom block block ∧
    ¬ ∃ c : ℂ, shift = c • (1 : End ℂ Pair) := by
  refine ⟨fun _ _ => rfl,?_⟩
  rintro ⟨c,h⟩
  have e := congrArg Prod.snd (DFunLike.congr_fun h (1,0))
  change (1 : ℂ) = c * 0 at e
  simp at e

theorem triangular (f : End ℂ Pair) (m : f ∈ Hom block block) (x y : ℂ) :
    f (x,y) = (x * (f (1,0)).1, x * (f (1,0)).2 + y * (f (1,0)).1) := by
  have a : f (0,1) = (0,(f (1,0)).1) := m () (1,0)
  have b : (x,y) = x • ((1,0) : Pair) + y • ((0,1) : Pair) := by ext <;> simp
  rw [b,map_add,map_smul,map_smul,a]
  ext <;> simp

theorem atom : Indecomp block := by
  apply (idempotents (by change Nontrivial Pair; infer_instance)).mpr
  intro f m e
  have a := DFunLike.congr_fun (show f * f = f from e) ((1,0) : Pair)
  change f ((f (1,0)).1,(f (1,0)).2) = f (1,0) at a
  rw [triangular f m] at a
  obtain ⟨u,v⟩ := Prod.ext_iff.mp a
  have b : (f (1,0)).1 * ((f (1,0)).1 - 1) = 0 := by
    rw [mul_sub,mul_one,sub_eq_zero]
    exact u
  change (f (1,0)).1 * (f (1,0)).2 + (f (1,0)).2 * (f (1,0)).1 = (f (1,0)).2 at v
  rcases mul_eq_zero.mp b with z|z
  · left
    simp [z] at v
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [triangular f m,z,← v]
    simp
  · right
    replace z := sub_eq_zero.mp z
    simp [z] at v
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [triangular f m,z,v]
    simp

theorem no_pairing (f : Hom line block) (g : Hom block line) : g.val.comp f.val = 0 := by
  apply LinearMap.ext
  intro x
  have e := f.property () x
  change f.val 0 = (0,(f.val x).1) at e
  rw [map_zero] at e
  have z : (f.val x).1 = 0 := (congrArg Prod.snd e).symm
  have w : f.val x = shift ((f.val x).2,0) := Prod.ext z rfl
  rw [comp_apply,w]
  exact g.property () _

theorem hom_without_copy : bottom ≠ 0 ∧ mult line block = 0 := by
  constructor
  · intro z
    have a := congrArg (fun f : Hom line block => (f.val 1).2) z
    exact one_ne_zero (α := ℂ) a
  · have z : pairing line block = 0 := by
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro g
      change res line (g.val.comp f.val) = 0
      rw [no_pairing,map_zero]
    rw [mult,z,range_zero,finrank_bot]

end Incidence.Gluing.Shear
