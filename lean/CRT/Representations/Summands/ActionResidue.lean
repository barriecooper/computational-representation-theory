module

public import CRT.Representations.Summands.ShearProbes
public import CRT.Representations.Summands.ProbeMatrices
public import CRT.Representations.Summands.Local
public import CRT.Representations.Summands.Multiplicity

/-! # The complex multiplicity functor and the information it discards -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open CategoryTheory Probes LinearMap
variable {I : Type} {W X Y Z : Rep I}

theorem action_unit (a : W ⟶ W) :
    IsIso a ↔ IsUnit (⟨a.val,a.property⟩ : commutant W) := by
  constructor
  · intro h
    exact ⟨⟨_,⟨(inv a).val,(inv a).property⟩,
      Subtype.ext (congrArg Subtype.val (IsIso.inv_hom_id a)),
      Subtype.ext (congrArg Subtype.val (IsIso.hom_inv_id a))⟩,rfl⟩
  · rintro ⟨u,e⟩
    let b := (↑u⁻¹ : commutant W)
    have l : b * (⟨a.val,a.property⟩ : commutant W) = 1 := by rw [← e]; exact u.inv_val
    have r : (⟨a.val,a.property⟩ : commutant W) * b = 1 := by rw [← e]; exact u.val_inv
    exact ⟨⟨b.val,b.property⟩,Subtype.ext (congrArg Subtype.val l),
      Subtype.ext (congrArg Subtype.val r)⟩

def localPoint (h : Indecomp W) : Point W where
  D := ℂ
  res := ((res W).comp (Hom W W).subtype).toAddMonoidHom
  one := res_one h
  mul a b := res_mul h b.property a.property
  onto c := by
    obtain ⟨a,e⟩ := residue_onto h c
    exact ⟨⟨a.val,a.property⟩,e⟩
  unit a := (action_unit a).trans (unit_test h _)

theorem agree (h : Indecomp W) (f : W ⟶ X) :
    f ∈ ker (pairing W X) ↔ negligible f := by
  rw [categorical h]
  exact forall_congr' fun g => (action_unit (𝟙 W - f ≫ g)).symm

abbrev TopSpace (W X : Rep I) := Hom W X ⧸ ker (pairing W X)

def descendPost (h : Indecomp W) (g : X ⟶ Y) : TopSpace W X →ₗ[ℂ] TopSpace W Y :=
  (ker (pairing W X)).mapQ _ (Summands.post g)
    (fun f hf => (agree h (f ≫ g)).mpr (((agree h f).mp hf).post g))

theorem descend_id (h : Indecomp W) (x : TopSpace W X) : descendPost h (𝟙 X) x = x := by
  induction x using Submodule.Quotient.induction_on with | _ f => rfl

theorem descend_comp (h : Indecomp W) (a : X ⟶ Y) (b : Y ⟶ Z) (x : TopSpace W X) :
    descendPost h (a ≫ b) x = descendPost h b (descendPost h a x) := by
  induction x using Submodule.Quotient.induction_on with | _ f => rfl

open scoped Classical in
theorem top_count {J : Type} [Fintype J] (A : Blocks X J) (h : Indecomp W)
    (k : ∀ j, Indecomp (A.obj j)) :
    Module.finrank ℂ (TopSpace W X) = Fintype.card (A.Matches W) :=
  quotient_dim.trans (count A h k)

end Incidence.Summands

namespace Incidence.Gluing.Shear
open CategoryTheory Summands Probes

theorem lost_shift : negligible nil ∧ F.map nil ≠ 0 := by
  constructor
  · apply (agree atom nil).mp
    apply (radical atom nil).mpr
    rintro ⟨g,_,e⟩
    have z : g 0 = (0,1) := e (0,1)
    rw [map_zero] at z
    exact zero_ne_one (α := ℂ) (congrArg Prod.snd z)
  · intro e
    exact one_ne_zero (α := ℂ) (congrArg Prod.snd (DFunLike.congr_fun e (1,0)))

end Incidence.Gluing.Shear
