module

public import CRT.Representations.Summands.Evaluation
public import CRT.Representations.Summands.Reconstruction

/-! # The simultaneous-action realization with exactly its intertwiners -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open CategoryTheory Probes
variable {I : Type} {W X Y Z : Rep I}

scoped instance actionCategory : Category.{0} (Rep I) where
  Hom := fun X Y => ↥(Hom X Y)
  id X := ⟨1,one_map X⟩
  comp f g := ⟨_,chain g.property f.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

scoped instance actionAdd : Preadditive (Rep I) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

scoped instance actionLinear : Linear ℂ (Rep I) where
  homModule X Y := inferInstanceAs (Module ℂ (Hom X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := rfl

def forget (I : Type) : Realization ℂ (Rep I) where
  V := Rep.V
  map := fun {X Y} => (Hom X Y).subtype
  unit _ _ := rfl
  comp _ _ _ := rfl

variable {T J : Type} {B : T → Rep I} [Fintype J]

def resolve (A : Presentation B X J) : Resolution B X J where
  tag := A.tag
  col := A.ins
  row := A.get
  total := by
    apply Subtype.ext
    change (∑ j, post (A.ins j) (A.get j)).val = (1 : Module.End ℂ X.V)
    rw [Submodule.coe_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact A.total x

def Blocks.resolution (A : Blocks X J) : Resolution A.obj X J :=
  resolve { tag := id, ins := fun j => ⟨_,A.into j⟩, get := fun j => ⟨_,A.onto j⟩,
            total := A.total }

def Blocks.reconstruct [DecidableEq J] (A : Blocks X J) :
    Coend A.obj X (forget I) ≃ₗ[ℂ] X.V := reconstruction (forget I) A.resolution

end Incidence.Summands
