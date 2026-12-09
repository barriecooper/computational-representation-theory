module

public import CRT.Examples.Foundations.Presentations.Examples
public import CRT.Foundations.Presentations.Pushout

@[expose] public section

namespace Incidence.Examples

def emptyTo (A : Presentation binarySignature) : Hom empty.toDiagram A.toDiagram :=
  ⟨fun _ v => v.elim0, fun _ e => e.elim0, fun _ _ e => e.elim0⟩

/-- In the pushout of the fold and the identity, the two right-hand
occurrences are identified, as both equal the single left-hand occurrence. -/
theorem pushout_fold_identifies :
    let right := Pushout.right fold (Hom.id (repeated Bool).toDiagram)
    right.occurrence () false = right.occurrence () true := by
  let g := Hom.id (repeated Bool).toDiagram
  have atFalse := congrArg (fun k => k.occurrence () false) (Pushout.commutes fold g)
  have atTrue := congrArg (fun k => k.occurrence () true) (Pushout.commutes fold g)
  exact atFalse.symm.trans atTrue

/-- Both ordered ports of the injected occurrence retain their common vertex. -/
theorem pushout_repeated_ports :
    let g := Hom.id (repeated Bool).toDiagram
    let e := (Pushout.right fold g).occurrence () false
    (Pushout.presentation fold g).port () (0 : Fin 2) e =
      (Pushout.presentation fold g).port () (1 : Fin 2) e := rfl

/-- With empty interface, even equal local occurrence indices remain distinct.
The disjoint-sum tag directly distinguishes the two images. -/
theorem pushout_empty_keeps_occurrences_distinct :
    let f := emptyTo (repeated Unit)
    (Pushout.left f f).occurrence () () ≠ (Pushout.right f f).occurrence () () := by
  dsimp only
  let f := emptyTo (repeated Unit)
  let tag : (Pushout.presentation f f).Occurrence () → Bool :=
    Quot.lift (Sum.elim (fun _ => false) (fun _ => true)) (by
      intro _ _ identification
      cases identification with
      | glue e => exact e.elim0)
  intro eq
  exact Bool.false_ne_true (congrArg tag eq)

/-- The two assignments agree on every vertex. Their distinct witnesses
over the same port values prevent a common extension. -/
theorem pushout_witness_incompatible :
    let A := repeated Unit
    let f := Hom.id A.toDiagram
    let M := (repeated Bool).toDiagram
    let p : Assignment A M := ⟨fun _ _ => (), fun _ _ => false, fun _ _ _ => rfl⟩
    let q : Assignment A M := ⟨fun _ _ => (), fun _ _ => true, fun _ _ _ => rfl⟩
    (p.restrict f).vertex = (q.restrict f).vertex ∧
      ¬ ∃ k : Assignment (Pushout.presentation f f) M,
        k.restrict (Pushout.left f f) = p ∧ k.restrict (Pushout.right f f) = q := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rintro ⟨k, hl, hr⟩
  have compatible := ((Pushout.assignmentEquiv _ _ _) k).property
  change (k.restrict (Pushout.left _ _)).restrict _ =
    (k.restrict (Pushout.right _ _)).restrict _ at compatible
  rw [hl, hr] at compatible
  exact Bool.false_ne_true (congrArg (fun m => m.occurrence () ()) compatible)

end Incidence.Examples
