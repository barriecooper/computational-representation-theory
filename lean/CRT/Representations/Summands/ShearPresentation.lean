module

public import CRT.Representations.Summands.ShearProbes
public import CRT.Representations.Summands.ProbeCokernel

/-! # A nonsplit presentation that recovers arrows but loses vectors -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Shear
open CategoryTheory Summands Probes

abbrev π : block ⟶ line := head

theorem through_shift {Z : Rep Unit} (b : block ⟶ Z) (e : nil ≫ b = 0) (x y : ℂ) :
    b.val (x,y) = b.val (x,0) := by
  have h : b.val (0,y) = 0 := DFunLike.congr_fun (congrArg Subtype.val e) (y,0)
  have a : ((x,y) : Pair) = (x,0) + (0,y) := by ext <;> simp
  rw [a,map_add,h,add_zero]

theorem presents_line : Presents shifts nil π where
  zero := rfl
  lift := by
    intro i f
    have z : nil ≫ (f : block ⟶ line) = 0 :=
      Subtype.ext (LinearMap.ext fun x => f.property () x)
    refine ⟨(f.val (1,0)) • (𝟙 block),Subtype.ext (LinearMap.ext ?_)⟩
    rintro ⟨x,y⟩
    change f.val (1,0) * x = f.val (x,y)
    rw [through_shift f z x y,show ((x,0) : Pair) = x • ((1,0) : Pair) by ext <;> simp,
      map_smul,smul_eq_mul,mul_comm]
  factor := by
    intro Z b e
    let g := b.val.comp (LinearMap.inl ℂ ℂ ℂ)
    have m : g ∈ Hom line Z := by
      intro i x
      change g 0 = Z.act i (b.val (x,0))
      rw [map_zero,← b.property]
      exact (DFunLike.congr_fun (congrArg Subtype.val e) (x,0)).symm
    refine ⟨⟨g,m⟩,Subtype.ext (LinearMap.ext ?_),?_⟩
    · rintro ⟨x,y⟩
      exact (through_shift b e x y).symm
    · intro a ha
      exact Subtype.ext (LinearMap.ext fun x =>
        DFunLike.congr_fun (congrArg Subtype.val ha) (x,0))

theorem exact_line : Pointwise shifts nil π where
  zero := presents_line.zero
  lift := presents_line.lift
  rel := by
    intro i b e
    change block ⟶ block at b
    have h : (b.val (1,0)).1 = 0 := DFunLike.congr_fun (congrArg Subtype.val e) (1,0)
    refine ⟨(b.val (1,0)).2 • (𝟙 block),Subtype.ext (LinearMap.ext ?_)⟩
    rintro ⟨x,y⟩
    change ((0,(b.val (1,0)).2 * x) : Pair) = b.val (x,y)
    rw [triangular _ b.property x y,h]
    simp [mul_comm]

theorem maps_from_line {Y : Rep Unit} (h : Family ℂ shifts line Y) :
    ∃! g : line ⟶ Y, Probes.post g = h :=
  presented (single shifts ()) (single shifts ()) presents_line h

theorem no_resolution {J : Type} [Fintype J] (R : Resolution shifts line J) : False := by
  have z (j : J) : R.row j ≫ R.col j = 0 :=
    Subtype.ext (no_pairing (R.row j) (R.col j))
  have e := R.total
  simp only [z,Finset.sum_const_zero] at e
  exact zero_ne_one (α := ℂ) (DFunLike.congr_fun (congrArg Subtype.val e) 1)

theorem forget_bijective : Function.Bijective (evalAt shifts F line) := by
  rw [exact_line.evaluation_iff F (single shifts ()) (single shifts ())]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u
    induction u using Submodule.Quotient.induction_on with
    | _ x =>
      intro h
      change x.1 = 0 at h
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(x.2,0),Prod.ext h.symm rfl⟩
  · intro x
    exact ⟨Submodule.Quotient.mk (x,0),rfl⟩

def fromLine : Realization ℂ (Rep Unit) where
  V X := ↥(Hom line X)
  map := fun {_ _} =>
    { toFun := fun f => Summands.post f
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (LinearMap.add_comp _ _ _)
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  unit _ _ := rfl
  comp _ _ _ := rfl

theorem not_onto : ¬ Function.Surjective (evalAt shifts fromLine line) := by
  intro h
  obtain ⟨u,hu⟩ := h (𝟙 line)
  rw [exact_line.evaluation fromLine (single shifts ()) (single shifts ()),
    LinearMap.comp_apply] at hu
  have a : ∀ v, exact_line.induced fromLine v ≠ 𝟙 line := by
    intro v
    induction v using Submodule.Quotient.induction_on with
    | _ b => exact fun e => cover.2 ⟨b,e⟩
  exact a _ hu

end Incidence.Gluing.Shear
