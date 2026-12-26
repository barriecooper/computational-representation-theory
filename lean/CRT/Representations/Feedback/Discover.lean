module

public import CRT.Representations.Feedback.EarDecision
public import CRT.Representations.Feedback.OwnerStars

/-!
# Finding uniform supports from base reachability

Use discover for the deletion trace, base preparations and pair count.
Use traversal for a solver input and recognises for completeness over
exact schedules. No enumeration of trees or Boolean cuts is required.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join Ears
variable {I T L O C : Type} [DecidableEq I]

/-- Executable directed tests for the discovered traversal. -/
def linksOf : Shape I → I → I → Bool
  | .tip _,_,_ => false
  | .join l r,i,j => linksOf l i j || linksOf r i j || decide (i = root l ∧ j = root r)

/-- The Boolean test describes precisely the links scanned by Join.run. -/
theorem linksOf_eq (s : Shape I) :
    (fun i j => linksOf s i j = true) = edge s := by
  funext i j
  induction s <;> simp_all [linksOf,edge,or_assoc]

variable [Fintype T] [DecidableEq T] [Fintype L] (Q : ChargedRunner T L O C)
  (r : I → T) (ids : List I) (ts : List T)

/-- Cache one orbit per root occurrence. Return trace, preparation count and probes. -/
def discover :=
  let bank := counted (fun i => (i,Q.reach (r i))) ids
  let z := recognise (fun i t => decide (i ∈ fibre bank.1 t)) ts ids
  (z.1,bank.2,z.2)

/-- A ready-to-run root traversal, if one exists. -/
def traversal := rebuild (Q.discover r ids ts).1

variable [AddMonoid C] (nd : ids.Nodup) (all : ∀ i, i ∈ ids) (full : ∀ t, t ∈ ts)
include nd all full

/-- The base table realises the desired incidence relation and the
counts include all rounds, with no new saturations during retries. -/
theorem discovery :
    Legal (fun i => Q.orbit (r i)) ids (Q.discover r ids ts).1 ∧
    (Q.discover r ids ts).2.1 = ids.length ∧
    (Q.discover r ids ts).2.2 ≤ ids.length * (ids.length * ids.length) := by
  simp only [discover,counted_eq]
  have h := verified (fun i t => decide (i ∈ fibre (ids.map fun j => (j,Q.reach (r j))) t))
    ts (R := fun i => Q.orbit (r i)) full (by intro i t; simp [fibre_mem Q r ids all]) ids nd
  exact ⟨h.1,trivial,h.2⟩

/-- A successful result certifies exactly the returned shape. -/
theorem discovered {s : Shape I} (e : Q.traversal r ids ts = some s) :
    Certified (fun i => Q.orbit (r i)) Set.univ s := by
  have h := decision (Q.discovery r ids ts nd all full).1
  unfold traversal at e
  rw [e,show labelsOf ids = Set.univ by ext; simp [labelsOf,all]] at h
  exact h

/-- Every possible orientation is covered. On failure even a different
root and construction order cannot give a uniformly sufficient tree. -/
theorem recognises :
    Q.traversal r ids ts = none ↔
    ¬ ∃ e : I → I → Bool, Schedule I Set.univ (fun i j => e i j = true) ∧ Q.Support r e := by
  constructor
  · rintro h ⟨e,s,a⟩
    have bad := (Ears.failure (Q.discovery r ids ts nd all full).1).mp h
    rw [show labelsOf ids = Set.univ by ext; simp [labelsOf,all]] at bad
    exact bad (forget ((exact_iff Q r e s).mp a))
  intro bad
  cases h : Q.traversal r ids ts with
  | none => rfl
  | some s =>
    have c := Q.discovered r ids ts nd all full h
    have d : Schedule I Set.univ (fun i j => linksOf s i j = true) := by
      rw [linksOf_eq]; exact c.exactLinks
    exact (bad ⟨linksOf s,d,(exact_iff Q r _ d).mpr (by rw [linksOf_eq]; exact c.running)⟩).elim

end Incidence.ChargedRunner
