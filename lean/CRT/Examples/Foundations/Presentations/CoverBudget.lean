module

public import CRT.Representations.Sections.Cover
public import CRT.Examples.Foundations.Presentations.CompositionExample
meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.SharedArithmetic

open Set BoundarySpan
open scoped ENat

def longPrefix : Hom (chain 1).toDiagram (chain 3).toDiagram where
  vertex _ v := v.castSucc.castSucc
  occurrence _ e := e.castSucc.castSucc
  port := by
    intro r i e
    change (if i.val = 2 then e.succ else e.castSucc).castSucc.castSucc =
      if i.val = 2 then e.castSucc.castSucc.succ else e.castSucc.castSucc.castSucc
    split <;> rfl

def longBranch (x : ℕ) : Assignment (chain 3) model where
  vertex _ := ![x, x*x, x*x+x*x, (x*x+x*x)+(x*x+x*x)]
  occurrence _ := ![(x, false, false), (x*x, true, false), (x*x+x*x, true, false)]
  port := by
    intro _ (i : Fin 3) (e : Fin 3)
    fin_cases e <;> fin_cases i <;> rfl

def longInput (a : Assignment (chain 3) model) : ℕ := a.vertex () (0 : Fin 4)
def longOutput (a : Assignment (chain 3) model) : ℕ := a.vertex () (3 : Fin 4)

def patches : Bool → Set ℕ
  | false => {n | n ≤ 2}
  | true => {n | 1 ≤ n}

theorem patches_cover : (⋃ b, patches b) = univ := by
  apply eq_univ_of_forall
  intro n
  by_cases h : n ≤ 2
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, by change 1 ≤ n; omega⟩

def leftPatches : (BoundarySpan.mk (Assignment (chain 2) model) input output).CoverFamily patches :=
  ⟨fun b => branchSection false (patches b), fun _ _ _ _ _ => rfl⟩

def rightPatches : (BoundarySpan.mk (Assignment (chain 3) model) longInput longOutput).CoverFamily patches :=
  ⟨fun _ => ⟨fun x => longBranch x.val, rfl⟩, fun _ _ _ _ _ => rfl⟩

theorem long_compatible (x : ℕ) :
    (branch false false x).restrict sharedPrefix = (longBranch x).restrict longPrefix := by
  apply Hom.ext_components
  · funext s v
    change Fin 2 at v
    fin_cases v <;> rfl
  · funext r e
    change Fin 1 at e
    fin_cases e
    rfl

def longReadout (x : ℕ) : ℕ × ℕ :=
  ((x*x)*(x*x), (x*x+x*x)+(x*x+x*x))

/-- Two genuinely different presentations on an overlapping spatial cover
share one occurrence at the interface. The assembled template is charged
four occurrences once for the whole domain. -/
theorem heterogeneous_cover_four :
    (Pushout.composedClass (f := sharedPrefix) (g := longPrefix) weights input output longOutput).Within
      univ longReadout 4 := by
  have hi (q : Pushout.Compatible sharedPrefix longPrefix model) :
      input q.val.1 = longInput q.val.2 :=
    congrArg (fun a : Assignment (chain 1) model => a.vertex () (0 : Fin 2)) q.property
  have h := Pushout.composed_cover_budget weights input longInput output longOutput hi patches longReadout
    leftPatches rightPatches (fun _ x => long_compatible x.val) (fun _ _ => rfl)
  have h₄ := h.2 (fun _ => (Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
    (fun _ => (Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  rwa [patches_cover, chain_cost, chain_cost, chain_cost] at h₄

theorem heterogeneous_template_cost :
    storedCost weights (Pushout.presentation sharedPrefix longPrefix) = 4 := by
  have h := Pushout.storedCost_add sharedPrefix longPrefix weights
    (fun _ => (Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
    (fun _ => (Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  rw [chain_cost, chain_cost, chain_cost] at h
  omega

theorem heterogeneous_cover_intrinsic :
    (Pushout.composedClass (f := sharedPrefix) (g := longPrefix) weights input output longOutput).intrinsic
      univ longReadout = 4 := by
  apply le_antisymm ((WitnessClass.intrinsic_le_iff _).mpr heterogeneous_cover_four)
  apply le_iInf
  intro _
  change (4 : ℕ∞) ≤ (storedCost weights (Pushout.presentation sharedPrefix longPrefix) : ℕ∞)
  rw [heterogeneous_template_cost]
  exact le_rfl

/-- Repeating the domain and keeping the same observable does not make
different occurrence witnesses compatible. -/
theorem repeated_patch_tag_obstruction :
    let Y := BoundarySpan.mk (Assignment (chain 2) model) input output
    let D : Bool → Set ℕ := fun _ => univ
    ∃ a b : Y.On univ, a.observe = b.observe ∧
      ¬ ∃ s : Y.On (⋃ i, D i),
        Y.restrictOn (subset_iUnion D false) s = a ∧
        Y.restrictOn (subset_iUnion D true) s = b := by
  let Y := BoundarySpan.mk (Assignment (chain 2) model) input output
  let D : Bool → Set ℕ := fun _ => univ
  let a : Y.On univ := ⟨fun x => branch true false x.val, rfl⟩
  let b : Y.On univ := ⟨fun x => branch true true x.val, rfl⟩
  refine ⟨a, b, rfl, ?_⟩
  rintro ⟨s, ha, hb⟩
  have hab : a = b := ha.symm.trans hb
  have hc := congrFun (congrArg Subtype.val hab) ⟨1, trivial⟩
  exact (branch_tag_mismatch 1).2.2 (congrArg (fun z => z.restrict sharedPrefix) hc)

end Incidence.SharedArithmetic
