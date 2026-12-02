module

public import Incidence.CompositionCost

@[expose] public section

namespace Incidence
namespace SharedArithmetic

open scoped ENat

def signature : Signature :=
  ⟨Unit, Unit, inferInstance, inferInstance, fun _ => 3, fun _ _ => ()⟩

/-- Each operation takes a repeated operand and returns either its square or its double. -/
def operation (double : Bool) (x : ℕ) : ℕ :=
  if double then x + x else x * x

def model : Model signature where
  Vertex _ := ℕ
  Occurrence _ := ℕ × Bool × Bool
  port _ i e := if i.val = 2 then operation e.2.1 e.1 else e.1

def chain (n : ℕ) : Presentation signature where
  Vertex _ := Fin (n + 1)
  Occurrence _ := Fin n
  port _ i e := if i.val = 2 then e.succ else e.castSucc
  finiteVertex _ := inferInstanceAs (Finite (Fin (n + 1)))
  finiteOccurrence _ := inferInstanceAs (Finite (Fin n))

def sharedPrefix : Hom (chain 1).toDiagram (chain 2).toDiagram where
  vertex _ v := v.castSucc
  occurrence _ e := e.castSucc
  port _ i e := by
    change (if i.val = 2 then e.succ else e.castSucc).castSucc =
      if i.val = 2 then e.castSucc.succ else e.castSucc.castSucc
    split <;> rfl

def wire (double : Bool) (x : ℕ) (v : Fin 3) : ℕ :=
  if v.val = 0 then x else if v.val = 1 then x * x else operation double (x * x)

def branch (double tag : Bool) (x : ℕ) : Assignment (chain 2) model where
  vertex _ := wire double x
  occurrence _ e := if e.val = 0 then (x, false, tag) else (x * x, double, false)
  port _ (i : Fin 3) (e : Fin 2) := by
    fin_cases e <;> fin_cases i <;> rfl

def input (a : Assignment (chain 2) model) : ℕ := a.vertex () (0 : Fin 3)
def output (a : Assignment (chain 2) model) : ℕ := a.vertex () (2 : Fin 3)

theorem branches_compatible (x : ℕ) :
    (branch false false x).restrict sharedPrefix = (branch true false x).restrict sharedPrefix := by
  apply Hom.ext_components
  · funext s v
    change Fin 2 at v
    fin_cases v <;> rfl
  · funext r e
    change Fin 1 at e
    fin_cases e
    rfl

theorem branch_tag_mismatch (x : ℕ) :
    (branch true false x).vertex = (branch true true x).vertex ∧
    output (branch true false x) = output (branch true true x) ∧
    (branch true false x).restrict sharedPrefix ≠ (branch true true x).restrict sharedPrefix := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact Bool.noConfusion (congrArg (fun a : Assignment (chain 1) model =>
    (a.occurrence () (0 : Fin 1)).2.2) h)

def weights : Weights signature := ⟨fun _ => 0, fun _ => 1⟩

theorem chain_cost (n : ℕ) : storedCost weights (chain n) = n := by
  classical
  have h : Nat.card (Fin n) = n := by simp
  have : Unique signature.Label := inferInstanceAs (Unique Unit)
  have : Subsingleton signature.VSort := inferInstanceAs (Subsingleton Unit)
  simp [storedCost, weights]
  exact h

theorem shared_cost : storedCost weights (Pushout.presentation sharedPrefix sharedPrefix) = 3 := by
  have h := Pushout.storedCost_add sharedPrefix sharedPrefix weights
    (fun _ => Fin.castSucc_injective _) (fun _ => Fin.castSucc_injective _)
  rw [chain_cost, chain_cost] at h
  omega

/-- The executable arithmetic shares the sharedPrefix multiplication. -/
def evaluate (x : ℕ) : ℕ × ℕ :=
  let y := x * x
  (y * y, y + y)

def branchSection (double : Bool) (D : Set ℕ) :
    (BoundarySpan.mk (Assignment (chain 2) model) input output).Section
      (Subtype.val : D → ℕ) :=
  ⟨fun x => branch double false x, rfl⟩

theorem input_compatible
    (q : Pushout.Compatible sharedPrefix sharedPrefix model) : input q.val.1 = input q.val.2 :=
  congrArg (fun a : Assignment (chain 1) model => a.vertex () (0 : Fin 2)) q.property

def gluedSection (D : Set ℕ) :
    (Pushout.gluedSpan (f := sharedPrefix) (g := sharedPrefix) input output output).Section
      (Subtype.val : D → ℕ) :=
  (Pushout.sectionEquiv input input output output input_compatible Subtype.val).symm
    ⟨(branchSection false D, branchSection true D), fun x => branches_compatible x⟩

theorem gluedSection_observe (D : Set ℕ) (x : D) :
    (gluedSection D).observe x = evaluate x := by
  rw [Pushout.sectionEquiv_observe input input output output input_compatible]
  let e := Pushout.sectionEquiv input input output output input_compatible (Subtype.val : D → ℕ)
  have h : e (gluedSection D) =
      ⟨(branchSection false D, branchSection true D), fun x => branches_compatible x⟩ :=
    e.apply_symm_apply _
  change ((e (gluedSection D)).val.1.observe x, (e (gluedSection D)).val.2.observe x) = evaluate x
  rw [h]
  rfl

theorem shared_intrinsic (D : Set ℕ) :
    (Pushout.composedClass (f := sharedPrefix) (g := sharedPrefix) weights input output output).intrinsic
      D evaluate ≤ (3 : ℕ∞) := by
  apply (WitnessClass.intrinsic_le_iff _).mpr
  exact Pushout.composed_within weights input input output output input_compatible
    (branchSection false D) (branchSection true D) (fun x => branches_compatible x)
    (fun _ => rfl) shared_cost.le

def empty : Presentation signature where
  Vertex _ := Fin 0
  Occurrence _ := Fin 0
  port _ _ := Fin.elim0
  finiteVertex _ := inferInstanceAs (Finite (Fin 0))
  finiteOccurrence _ := inferInstanceAs (Finite (Fin 0))

def emptyLeg : Hom empty.toDiagram (chain 2).toDiagram :=
  ⟨fun _ => Fin.elim0, fun _ => Fin.elim0, fun _ _ e => Fin.elim0 e⟩

theorem duplicated_cost : storedCost weights (Pushout.presentation emptyLeg emptyLeg) = 4 := by
  have h := Pushout.storedCost_add emptyLeg emptyLeg weights
    (fun _ v => Fin.elim0 v) (fun _ e => Fin.elim0 e)
  have zero : storedCost weights empty = 0 := by
    classical
    have : Unique signature.Label := inferInstanceAs (Unique Unit)
    simp [storedCost, weights, empty]
  rw [zero, Nat.add_zero, chain_cost] at h
  exact h

theorem shared_strict_saving :
    storedCost weights (Pushout.presentation sharedPrefix sharedPrefix) <
      storedCost weights (Pushout.presentation emptyLeg emptyLeg) := by
  rw [shared_cost, duplicated_cost]
  decide

/-- Two copies of the program, each with its own first multiplication. -/
def evaluateDuplicated (x : ℕ) : ℕ × ℕ :=
  let leftSquare := x * x
  let rightSquare := x * x
  (leftSquare * leftSquare, rightSquare + rightSquare)

theorem evaluate_duplicated_eq (x : ℕ) : evaluateDuplicated x = evaluate x := rfl

theorem no_glued_tag_mismatch (x : ℕ) :
    ¬ ∃ k : Assignment (Pushout.presentation sharedPrefix sharedPrefix) model,
      k.restrict (Pushout.left sharedPrefix sharedPrefix) = branch true false x ∧
      k.restrict (Pushout.right sharedPrefix sharedPrefix) = branch true true x := by
  rintro ⟨k, hl, hr⟩
  have h := (Pushout.assignmentEquiv sharedPrefix sharedPrefix model k).property
  change (k.restrict (Pushout.left sharedPrefix sharedPrefix)).restrict sharedPrefix =
    (k.restrict (Pushout.right sharedPrefix sharedPrefix)).restrict sharedPrefix at h
  rw [hl, hr] at h
  exact (branch_tag_mismatch x).2.2 h

end SharedArithmetic
end Incidence
