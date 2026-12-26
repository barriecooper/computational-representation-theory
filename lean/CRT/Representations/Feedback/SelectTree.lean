module

public import CRT.Representations.Feedback.PairBudget

/-!
# Selecting a minimum-budget sufficient tree
Materialise ordered pair values before Prim. Test the exact fibre
target on the resulting shape. No link predicate is evaluated at runtime.
-/

@[expose] public section
namespace Incidence.Prim
open ChargedRunner Join
variable {I A T L O C : Type} [DecidableEq I] [Fintype I]

/-- Build an association list of edge values once, including diagonal padding. -/
def matrix (ids : List I) (w : I × I → Value) :=
  counted (fun p => (p,w p)) (ids ×ˢ ids)

/-- First hit on the edge table. -/
def query (data : List ((I × I) × Value)) (p : I × I) :=
  data.foldr (fun a b => if a.1 = p then a.2 else b) 0

omit [Fintype I] in
/-- Complete enumeration supplies every pair and fixes the preparation count. -/
theorem matrix_eq (ids : List I) (all : ∀ i, i ∈ ids) (w : I × I → Value) :
    query (matrix ids w).1 = w ∧ (matrix ids w).2 = ids.length * ids.length := by
  simp only [matrix,counted_eq,List.length_product,and_true]
  funext p
  have h : p ∈ ids ×ˢ ids := List.mem_product.mpr ⟨all _,all _⟩
  generalize ids ×ˢ ids = xs at *
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = p
    · simp [query,e]
    simp only [query,List.map_cons,List.foldr_cons,ite_eq_right e]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

variable [Fintype T] [DecidableEq T] [Fintype L] [AddMonoid C]
  (Q : ChargedRunner T L O C) (r : I → T) (ids : List I) (d : Input I A)

/-- Choose the first label as root. The empty list has no schedule. -/
def select :=
  let data := (regions Q r ids).1
  let w := query (matrix ids (values data d)).1
  ids.head?.bind fun x =>
    let s := plan ids w x
    if (tally w s).1 = goal data then some s else none

/-- A sufficient spanning relation in any orientation. -/
def Supports (e : I → I → Bool) :=
  Schedule I Set.univ (fun i j => e i j = true) ∧ Q.Support r e

variable (all : ∀ i, i ∈ ids)
include all
/-- The chosen traversal minimises total component excess even on failure.
When the rival is sufficient the chosen traversal costs no more. -/
theorem comparePlan (x : I) :
    let w := values (regions Q r ids).1 d
    let s := plan ids w x
    Built Finset.univ s ∧
    ((tally w s).1 = goal (regions Q r ids).1 ↔ ∃ e, Supports Q r e) ∧
    ((tally w s).1 = goal (regions Q r ids).1 ↔ Q.Support r (linksOf s)) ∧
    ∀ e : I → I → Bool, Schedule I Set.univ (fun i j => e i j = true) →
      Weight.excess Q r (linksOf s) ≤ Weight.excess Q r e ∧
      (Q.Support r e → budget d s ≤ (∑ p ∈ arcs (fun i j => e i j = true), w p).2) := by
  intro w s
  obtain ⟨a,b⟩ := optimal ids w all (symmetric _ _) x
  have t : Schedule I Set.univ (fun i j => linksOf s i j = true) := by
    rw [linksOf_eq,← Finset.coe_univ]
    exact a.exactLinks
  have z : total w s = tally w s := (tally_eq _ _ a.unique).symm
  have f : (tally w s).1 = Weight.score Q r (linksOf s) := by
    rw [← z,← first Q r ids all d,linksOf_eq]; rfl
  have aux (e : I → I → Bool) (u : Schedule I Set.univ (fun i j => e i j = true)) :
      Weight.score Q r e ≤ Weight.score Q r (linksOf s) ∧
      (Weight.score Q r e = Weight.score Q r (linksOf s) →
        budget d s ≤ (∑ p ∈ arcs (fun i j => e i j = true), w p).2) := by
    have k := (compareKey _ _).mp (b _ u)
    rw [show plan ids w x = s from rfl,z,f] at k
    dsimp only [w] at *
    rw [first Q r ids all d,second] at k
    exact k
  rw [goal_eq Q r ids all,f]
  refine ⟨a,Weight.maximum Q r t (fun e u => (aux e u).1),Weight.tight Q r t,?_⟩
  intro e u
  obtain ⟨l,h⟩ := aux e u
  have := Weight.deficit Q r t
  have := Weight.deficit Q r u
  constructor
  · omega
  intro v
  have := (Weight.tight Q r u).mpr v
  apply h
  omega

/-- Recognition is complete, including the empty case. -/
theorem absent : select Q r ids d = none ↔ ¬ ∃ e, Supports Q r e := by
  unfold select
  simp only [(matrix_eq ids all _).1]
  cases h : ids.head? with
  | none =>
    have z := List.head?_eq_none_iff.mp h
    subst ids
    simp only [Option.bind_none,true_iff]
    rintro ⟨e,t,_⟩
    have empty (J : Set I) (f) (s : Schedule I J f) : False := by
      cases s with
      | root i => simpa using all i
      | @attach _ _ i _ => simpa using all i
    exact empty _ _ t
  | some x =>
    simp [(comparePlan Q r ids d all x).2.1]

/-- Certification and budget comparison with every sufficient schedule. -/
theorem selected {s : Shape I} (h : select Q r ids d = some s) :
    Ears.Certified (fun i => Q.orbit (r i)) Set.univ s ∧
    ∀ e, Supports Q r e → budget d s ≤
      (∑ p ∈ arcs (fun i j => e i j = true), values (regions Q r ids).1 d p).2 := by
  unfold select at h
  simp only [(matrix_eq ids all _).1] at h
  obtain ⟨x,_,k⟩ := Option.bind_eq_some_iff.mp h
  split at k
  next v =>
    cases k
    obtain ⟨a,_,b,c⟩ := comparePlan Q r ids d all x
    have t := a.exactLinks
    rw [Finset.coe_univ] at t
    have l := (exact_iff Q r _ (show Schedule I Set.univ
      (fun i j => linksOf _ i j = true) from by rw [linksOf_eq];exact t)).mp (b.mp v)
    rw [linksOf_eq] at l
    exact ⟨⟨a.unique,by simpa using a.covers,t,l⟩,fun e u => (c e u.1).2 u.2⟩
  contradiction
end Incidence.Prim
