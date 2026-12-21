module

public import CRT.Representations.Feedback.Fanout

/-!
# When a replicated source saves deliveries

Two fixed charts each have m exclusive consumers of one shared root.
For example m = 2 gives costs five and four before the fee. `profile`
classifies every feasible execution on these footprints, irrespective
of rank choices or which copy owns the root. Remote reads are billed
per destination, including equal payloads.
-/

@[expose] public section

namespace Incidence.Branch

open Finset Replica
open scoped Classical

/-- The external source is none. Each leaf has a side and a local index. -/
abbrev Site (m : ℕ) := Option (Bool × Fin m)

variable {m : ℕ}

/-- Both the source itself and all its consumers read the root. -/
def readRoot (_ : Site m) : Site m := none

/-- The exclusive consumers in one chart. -/
def leaves (m : ℕ) (i : Bool) : Finset (Site m) :=
  univ.image fun j => some (i,j)

private theorem leaf (i j : Bool) (k : Fin m) :
    some (j,k) ∈ leaves m i ↔ i = j := by simp [leaves]

/-- Reserve the root in both footprints, with no overlap on consumers. -/
def boxes (m : ℕ) (i : Bool) := insert none (leaves m i)

/-- Execute the root on the false side, optionally also on the true side. -/
def plan (m : ℕ) (both : Bool) : Replica (@readRoot m) Bool where
  footprint := boxes m
  active i := if i = false ∨ both = true then boxes m i else leaves m i
  inside i := by split <;> simp [boxes]
  owner x := match x with | none => false | some a => a.1
  runs x := by
    rcases x with _ | ⟨i,k⟩
    · simp [boxes]
    · cases i <;> cases both <;> simp [boxes,leaf]
  rank x := if x.isSome then 1 else 0
  earlier x h := by cases x <;> simp [readRoot] at *

variable (P : Replica (@readRoot m) Bool) (box : P.footprint = boxes m)
include box

private theorem side (i j : Bool) (k : Fin m) (h : some (j,k) ∈ P.active i) : i = j := by
  have t := P.inside i h
  rw [box] at t
  simpa [boxes,leaf] using t

private theorem local_leaf (i : Bool) (k : Fin m) :
    P.owner (some (i,k)) = i ∧ some (i,k) ∈ P.active i := by
  have t := P.runs (some (i,k))
  have e := side P box _ _ _ t
  rw [e] at t
  exact ⟨e,t⟩

private theorem bill (i : Bool) :
    (P.paid i).card = if none ∈ P.active i then 1 else m := by
  have eq : P.paid i = if none ∈ P.active i then {none} else leaves m i := by
    ext x
    rw [billed]
    rcases x with _ | ⟨j,k⟩
    · split <;> simp_all [readRoot,leaves]
    have a : some (j,k) ∈ P.active i ↔ i = j :=
      ⟨side P box i j k,fun h => h.symm ▸ (local_leaf P box j k).2⟩
    split <;> simp_all [readRoot,leaf]
  rw [eq]
  split
  · rfl
  · unfold leaves
    rw [card_image_of_injective _ (by intro a b h; simpa using h),card_univ,Fintype.card_fin]

private theorem extra (i : Bool) :
    ((P.active i).filter fun x => P.owner x ≠ i).card =
      if none ∈ P.active i ∧ P.owner none ≠ i then 1 else 0 := by
  have eq : (P.active i).filter (fun x => P.owner x ≠ i) =
      if none ∈ P.active i ∧ P.owner none ≠ i then {none} else ∅ := by
    ext x
    rcases x with _ | ⟨j,k⟩
    · split <;> simp_all
    have a : some (j,k) ∈ P.active i ↔ i = j :=
      ⟨side P box i j k,fun h => h.symm ▸ (local_leaf P box j k).2⟩
    split <;> simp [a,(local_leaf P box j k).1,ne_comm]
  rw [eq]
  split <;> rfl

/-- All plans have one of two resource pairs. The root's own external
read is paid once for each active copy. Both setups are included. -/
theorem profile :
    P.cost 0 = (if none ∈ P.active false ∧ none ∈ P.active true then 4 else m+3) ∧
    P.extras = (if none ∈ P.active false ∧ none ∈ P.active true then 1 else 0) := by
  have t := P.runs none
  have aux : P.extras = ∑ i, if none ∈ P.active i ∧ P.owner none ≠ i then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    convert extra P box i using 2
    ext x
    simp
  rw [tariff,entries,aux,Fintype.card_bool,Fintype.sum_bool,Fintype.sum_bool,bill P box,bill P box]
  cases e : P.owner none <;> rw [e] at t <;>
    by_cases a : none ∈ P.active false <;> by_cases b : none ∈ P.active true <;>
    simp_all <;> omega

omit box in
/-- Both profiles are realised with the same two provisioned labels. -/
theorem examples (m : ℕ) (b : Bool) :
    (plan m b).cost 0 = (if b then 4 else m+3) ∧ (plan m b).extras = (if b then 1 else 0) := by
  have t := profile (plan m b) rfl
  cases b <;> simpa [plan,boxes,leaves] using t

end Incidence.Branch
