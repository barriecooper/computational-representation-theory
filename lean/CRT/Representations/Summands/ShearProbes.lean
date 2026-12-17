module

public import CRT.Representations.Summands.ActionProbes
public import CRT.Algebraic.Deformation.ShearSummands

/-! # Losing a probe, a relation or a lift on the same nonsplit shear -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing.Shear
open CategoryTheory Summands Probes
open scoped TensorProduct DirectSum

abbrev lines (_ : Unit) := line
abbrev shifts (_ : Unit) := block
abbrev F := Summands.forget Unit

theorem invisible :
    (head : block ⟶ line) ≠ 0 ∧
    Probes.post (k := ℂ) (P := lines) (X := block) (Y := line) head = Probes.post 0 := by
  constructor
  · intro h
    exact one_ne_zero (α := ℂ) (DFunLike.congr_fun (congrArg Subtype.val h) (1,0))
  apply Probes.ext
  intro i f
  exact Subtype.ext (no_pairing f head)

theorem cover : Function.Surjective head.val ∧
    ¬ ∃ s : line ⟶ block, s ≫ head = 𝟙 line := by
  refine ⟨fun x => ⟨(x,0),rfl⟩,?_⟩
  rintro ⟨s,h⟩
  exact one_ne_zero (α := ℂ) (DFunLike.congr_fun
    ((congrArg Subtype.val h).symm.trans (no_pairing s head)) 1)

theorem missed : ¬ Function.Surjective (evalAt lines F block) := by
  have e : (F.map (X := block) (Y := line) head).comp (evalAt lines F block) = 0 := by
    apply on_generators
    intro i f x
    rw [LinearMap.comp_apply,eval_pair]
    exact DFunLike.congr_fun (no_pairing f head) x
  intro h
  obtain ⟨u,hu⟩ := h (1,0)
  have a := DFunLike.congr_fun e u
  rw [LinearMap.comp_apply,hu] at a
  exact one_ne_zero (α := ℂ) a

/-- The ordinary first-coordinate projector is not even an arrow upstairs. -/
theorem fails_to_lift :
    let p := left.prod (0 : Pair →ₗ[ℂ] ℂ)
    p.comp p = p ∧ ¬ ∃ f : block ⟶ block, F.map f = p := by
  intro p
  refine ⟨rfl,?_⟩
  rintro ⟨f,e⟩
  have a : F.map f (shift (1,0)) = shift (F.map f (1,0)) := f.property () (1,0)
  rw [e] at a
  exact zero_ne_one (α := ℂ) (congrArg Prod.snd a)

def restored := reconstruction F (single shifts ())

def nil : block ⟶ block := ⟨shift,nonscalar.1⟩

/-- This functional distinguishes the two sides before imposing balance. -/
def witness : (block ⟶ block) →ₗ[ℂ] Pair →ₗ[ℂ] Pair where
  toFun f := ((f.val (1,0)).1) • LinearMap.id
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

theorem relation_needed :
    ∃ u : Raw shifts block F, u ≠ 0 ∧ u ∈ relations shifts block F := by
  let u := symbol shifts block F () nil (1,0) -
    symbol shifts block F () (𝟙 block) (0,1)
  refine ⟨u,?_,?_⟩
  · let g : Raw shifts block F →ₗ[ℂ] Pair :=
      DirectSum.toModule ℂ Unit Pair fun _ => TensorProduct.lift witness
    have e (f : block ⟶ block) (v : Pair) :
        g (symbol shifts block F () f v) = witness f v := by
      change g (DirectSum.lof ℂ Unit (Piece shifts block F) () (f ⊗ₜ[ℂ] v)) = _
      unfold g
      rw [DirectSum.toModule_lof]
      rfl
    intro h
    have a := congrArg g h
    unfold u at a
    rw [map_sub,e,e,map_zero] at a
    have b := congrArg Prod.snd a
    change (0 : ℂ) * 0 - 1 * 1 = 0 at b
    norm_num at b
  unfold relations
  exact Submodule.subset_span ⟨(),(),nil,𝟙 block,(1,0),rfl⟩

end Incidence.Gluing.Shear
