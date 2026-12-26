module

public import CRT.Representations.Feedback.SparseCache
public import CRT.Representations.Feedback.BagWork
public import Mathlib.Data.Fintype.Pi

/-!
# Executable supports and source counters

Use construct with duplicate-free state and root enumerations. Its stored
list may repeat links across fibres. Use checkCuts as a slower independent
certificate for arbitrary proposed links.
-/

@[expose] public section
namespace Incidence.ChargedRunner
variable {I S T L O C : Type}

/-- Invoke f at each occurrence and count the invocations, excluding
the cost of evaluating f itself. -/
def counted {A B : Type} (f : A → B) : List A → List B × ℕ
  | [] => ([],0)
  | x::xs =>
    let tail := counted f xs
    (f x :: tail.1,tail.2+1)

/-- Refinement to ordinary map with one application per input. -/
theorem counted_eq {A B : Type} (f : A → B) (xs : List A) :
    counted f xs = (xs.map f,xs.length) := by
  induction xs <;> simp_all [counted]

variable [DecidableEq I] [Fintype T] [DecidableEq T] [Fintype L]
  (Q : ChargedRunner T L O C) (r : I → T) (owner : T → I)

/-- Retain labels whose cached orbit contains the target. -/
def fibre (data : List (I × Finset T)) (t : T) :=
  (data.filter fun z => decide (t ∈ z.2)).map Prod.fst

/-- Emit one orientation from the owner, deleting its own occurrence. -/
def spokes (owner : T → I) (data : List (I × Finset T)) (t : T) :=
  ((fibre data t).erase (owner t)).map fun i => (owner t,i)

/-- Prepare one base orbit per supplied root occurrence and reuse it
for all states. The second component counts orbit preparations. -/
def construct (ids : List I) (ts : List T) :=
  let data := counted (fun i => (i,Q.reach (r i))) ids
  (ts.flatMap (spokes owner data.1),data.2)

/-- Root preparation count is independent of the number of target states. -/
theorem calls (ids : List I) (ts : List T) :
    (Q.construct r owner ids ts).2 = ids.length := by simp [construct,counted_eq]

/-- Short-circuit adjacency scan and number of pair comparisons. -/
def probe (p : I × I) : List (I × I) → Bool × ℕ
  | [] => (false,0)
  | x::xs => if x = p then (true,1) else
      let a := probe p xs
      (a.1,a.2+1)

/-- A lookup costs at most one pass through the raw list. -/
theorem probe_spec (p : I × I) (xs : List (I × I)) :
    ((probe p xs).1 = true ↔ p ∈ xs) ∧ (probe p xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih =>
    by_cases h : x = p
    · simp [probe,h]
    simp [probe,h,Ne.symm h,ih.1,ih.2]

variable [AddMonoid C]

omit [DecidableEq I] in
/-- The cached incidence list computes the semantic fibre. -/
theorem fibre_mem (ids : List I) (all : ∀ i, i ∈ ids) (t : T) (i : I) :
    i ∈ fibre (ids.map fun j => (j,Q.reach (r j))) t ↔ t ∈ Q.orbit (r i) := by
  simp [fibre,List.mem_map,List.mem_filter,reach_iff,all]

/-- Owner-star support, including when several states emit the same pair. -/
theorem constructed (ids : List I) (ts : List T) (all : ∀ i, i ∈ ids)
    (full : ∀ t, t ∈ ts) (own : ∀ t, t ∈ Q.orbit (r (owner t))) :
    Q.Support r (fun i j => (probe (i,j) (Q.construct r owner ids ts).1).1) := by
  intro t c h i j u v
  have k (l) (m : t ∈ Q.orbit (r l)) : c (owner t) = c l := by
    by_cases a : l = owner t
    · rw [a]
    apply h _ _ _ (own t) m
    rw [(probe_spec _ _).1,construct,counted_eq]
    apply List.mem_flatMap.mpr
    refine ⟨t,full t,List.mem_map.mpr ⟨l,?_,rfl⟩⟩
    rw [List.mem_erase_of_ne a]
    exact (Q.fibre_mem r ids all t l).mpr m
  exact (k i u).symm.trans (k j v)

/-- Exact occurrence count before removing duplicates across states. -/
theorem occurrences (ids : List I) (ts : List T) (all : ∀ i, i ∈ ids)
    (own : ∀ t, t ∈ Q.orbit (r (owner t))) :
    (Q.construct r owner ids ts).1.length =
      (ts.map fun t => (fibre (ids.map fun j => (j,Q.reach (r j))) t).length - 1).sum := by
  simp only [construct,counted_eq]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    rw [spokes,List.length_map,List.length_erase_of_mem
      ((Q.fibre_mem r ids all t _).mpr (own t))]

variable [Fintype I]

/-- Exhaustive Boolean cut checker for small alternative certificates. -/
def checkCuts (e : I → I → Bool) : Bool :=
  decide (∀ t : T, ∀ c : I → Bool,
    (∀ i j, e i j = true → t ∈ Q.reach (r i) → t ∈ Q.reach (r j) → c i = c j) →
    ∀ i j, t ∈ Q.reach (r i) → t ∈ Q.reach (r j) → c i = c j)

/-- Enumeration detects exactly the supports, at exponential cost in roots. -/
theorem check_iff (e : I → I → Bool) :
    Q.checkCuts r e = true ↔ Q.Support r e := by
  simp only [checkCuts,decide_eq_true_eq,Support,Along,reach_iff]

namespace Cache
variable [Fintype S] [DecidableEq S] (P : ChargedRunner S L O C) (M : Market I S T)

/-- Instrument the candidate mapping before eligibility and coherence
filtering. One prepare body evaluates one saturation. -/
def measuredBank : List I → List (I × List (Row S)) × ℕ
  | [] => ([],0)
  | i::ids =>
    let data := counted (prepare P M) (M.candidates i)
    let rows := data.1.filter fun a =>
      decide (M.project a.1 = M.roots i) && a.2.all M.eligible && agree M a a
    let tail := measuredBank ids
    ((i,rows)::tail.1,data.2+tail.2)

omit [Fintype I] [DecidableEq I] [Fintype T] [AddMonoid C] in
/-- The counted pass returns the exact cache including order and duplicates,
with one preparation invocation per listed start in this source model. -/
theorem bank_calls (ids : List I) : measuredBank P M ids = (bank P M ids,starts M ids) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [measuredBank,counted_eq,ih]
    simp [bank,starts,localRows]

end Cache
end Incidence.ChargedRunner
