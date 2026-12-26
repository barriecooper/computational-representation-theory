module

public import CRT.Representations.Feedback.CyclicSection

/-!
# Work at bounded bag width

Count full local tuples before pruning and actual Boolean calls made by
the message scans. Distinguish these from key comparisons, list work
and the cost of materialising reachable endpoints.
-/

@[expose] public section
namespace Incidence.Bags
open Join
variable {I B A : Type} [DecidableEq I] [DecidableEq B] [Inhabited A]
  [DecidableEq A] {p : Problem I A} {l : Layout I B} {w d : ℕ}

/-- Number of binary message scans. A traversal with k links has k+1 tips. -/
def links : Shape B → ℕ
  | .tip _ => 0
  | .join a b => links a + links b + 1

/-- Sum of complete products over the original traversal before filtering. -/
def generatedCount (p : Problem I A) (l : Layout I B) : Shape B → ℕ
  | .tip b => (tuples p (l.bag b)).length
  | .join a b => generatedCount p l a + generatedCount p l b

variable (v : Valid p l w) (h : ∀ i, (p.domain i).length ≤ d)
include v h

omit [DecidableEq A] in
/-- Empty bags still generate one row even at domain bound zero. -/
theorem width_bound (b : B) :
    (tuples p (l.bag b)).length ≤ (max 1 d)^(w+1) :=
  (tuple_bound p _ (fun i => (h i).trans (le_max_right 1 d)) _).trans
    (Nat.pow_le_pow_right (by omega) (v.width b))

omit [DecidableEq A] in
/-- All complete tuples, including those the filter rejects. -/
theorem all_products (s : Shape B) :
    generatedCount p l s ≤ (links s + 1) * (max 1 d)^(w+1) := by
  induction s with
  | tip b => simpa [links,generatedCount] using width_bound v h b
  | join a b x y =>
    simp only [generatedCount,links,Nat.add_mul,one_mul] at *
    omega

/-- The sum of adjacent row products bounds the implementation counter
and is itself bounded by a uniform width estimate. -/
theorem scans (s : Shape B) :
    (run (input p l) s).2 ≤ budget (input p l) s ∧
    budget (input p l) s ≤ links s * ((max 1 d)^(w+1))^2 := by
  refine ⟨(work _ _).2,?_⟩
  have row (b) : ((input p l).rows b).length ≤ (max 1 d)^(w+1) :=
    (List.length_filter_le _ _).trans (width_bound v h b)
  induction s with
  | tip b => simp [budget,links]
  | join a b x y =>
    rw [budget,links,Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add x y) (by
      rw [sq]; exact Nat.mul_le_mul (row _) (row _))

end Incidence.Bags

namespace Incidence.ChargedRunner.Cache
variable {I S T L O C : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype L] [DecidableEq T] [Fintype T] [AddMonoid C]
  {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {M : Market I S T} {ids : List I} {links : I → I → Bool}

/-- The usable domain never exceeds the raw candidate count. -/
theorem size (a : Safe P Q M ids links) (i : I) :
    ((problem P M ids links).domain i).length ≤ (M.candidates i).length := by
  change (fetch (bank P M ids) i).length ≤ _
  rw [fetch_bank P M ids i (a.listed i)]
  unfold localRows
  exact (List.length_filter_le _ _).trans (by simp)

/-- Number of entries visited by the preparation map before filtering. -/
def starts (M : Market I S T) (ids : List I) :=
  (ids.flatMap M.candidates).length

omit [DecidableEq I] [DecidableEq T] [Fintype T] [AddMonoid C] in
/-- Mapped lengths count candidate occurrences, including duplicate pins.
See bank_calls in OwnerStars for a counted refinement of the cache pass. -/
theorem preparations (P : ChargedRunner S L O C) (M : Market I S T) (ids : List I) :
    (ids.flatMap fun i => (M.candidates i).map (prepare P M)).length = starts M ids := by
  unfold starts
  induction ids with
  | nil => rfl
  | cons i ids h => simp [h]

omit [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq T]
  [Fintype T] [AddMonoid C] in
/-- Explicit preparation bound for an enumeration of the roots. -/
theorem start_bound (M : Market I S T) (ids : List I) (d : ℕ)
    (h : ∀ i, (M.candidates i).length ≤ d) : starts M ids ≤ ids.length*d := by
  unfold starts
  induction ids with
  | nil => simp
  | cons i ids ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add ih (h i))

end Incidence.ChargedRunner.Cache
