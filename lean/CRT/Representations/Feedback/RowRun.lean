module

public import CRT.Representations.Feedback.AutoSection

/-!
# Transporting a complete scan through row preparation
Embedding preserves the ordered list, tie decisions and every pair count.
No validity assumption on the shape is needed for the simulation.
-/

@[expose] public section
namespace Incidence.Join
variable {I A B : Type} [DecidableEq I] (f : A → B)

/-- Replace payloads while retaining the same trace bill. -/
def liftPlan (x : Plan I A) : Plan I B := ⟨f ∘ x.pick,x.bill⟩

omit [DecidableEq I] in
/-- Earliest minimum is preserved, even with duplicate rows. -/
theorem liftBest (xs : List (Plan I A)) :
    best (xs.map (liftPlan f)) = (best xs).map (liftPlan f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,best,ih,best]
    cases best xs with
    | none => rfl
    | some y =>
      by_cases h : x.bill ≤ y.bill <;> simp [liftPlan,h]

/-- A row representation preserving tests and prices preserves the full run. -/
theorem liftRun (a : Input I A) (b : Input I B)
    (rows : ∀ i, b.rows i = (a.rows i).map f)
    (test : ∀ i j x y, b.test i j (f x) (f y) = a.test i j x y)
    (price : ∀ i x, b.price i (f x) = a.price i x) (s : Shape I) :
    run b s = ((run a s).1.map (liftPlan f),(run a s).2) := by
  induction s with
  | tip i => simp [run,rows,List.map_map,Function.comp_def,liftPlan,price]
  | join l r hl hr =>
    simp only [run,hl,hr,List.length_map,Prod.mk.injEq,and_true]
    rw [List.filterMap_map,List.map_filterMap]
    apply List.filterMap_congr
    intro x _
    have merge_eq (y : Plan I A) :
        merge r (liftPlan f x) (liftPlan f y) = liftPlan f (merge r x y) := by
      simp only [merge,liftPlan,Function.comp_def,apply_ite f]
    simp only [choices,List.filter_map,Function.comp_def,liftPlan,test]
    change (best (List.map (liftPlan f) _)).map _ = _
    rw [liftBest,Option.map_map]
    rw [Option.map_map]
    exact congrArg (fun g => Option.map g (best (choices a l r (run a r).1 x))) (funext merge_eq)

end Incidence.Join

namespace Incidence.ChargedRunner.Cache
open Join
variable {I S T L O C : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]
  (P : ChargedRunner S L O C) (M : Market I S T)

/-- Direct traversal input on an already prepared association list. -/
def direct (data : List (I × List (Row S))) : Input I (Row S) where
  rows := fetch data
  test _ _ := agree M
  price i a := ∑ t : T, if M.owner t = i then M.weight (get M a t) else 0

/-- One scan supplies both the purchase and the actual comparison count. -/
def evaluate (data : List (I × List (Row S))) (s : Shape I) :=
  let z := run (direct M data) s
  ((best z.1).map (fun p => (readback M p.pick,p.bill)),z.2)

/-- Exact domain list with multiplicities and order. -/
theorem prepared (full : ∀ u, u ∈ M.states) (i : I) :
    localRows P M i = ((P.table M).rows i).map (prepare P M) := by
  unfold localRows table
  rw [List.filter_map]
  congr 1
  apply congrArg (fun f => List.filter f (M.candidates i))
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [agreement P M full,compatible_iff,List.all_eq_true,present P M full,reach_iff]
  intros; rfl

/-- Cached purchases agree as functions, including the actual tie breaker. -/
theorem evaluated (ids : List I) (all : ∀ i, i ∈ ids) (full : ∀ u, u ∈ M.states)
    (s : Shape I) :
    evaluate M (bank P M ids) s = (P.purchase M s,(run (P.table M) s).2) := by
  have h := liftRun (prepare P M) (P.table M) (direct M (bank P M ids))
    (fun i => (fetch_bank P M ids i (all i)).trans (prepared P M full i))
    (by intro i j x y; apply Bool.eq_iff_iff.mpr; simp [direct,table,agreement P M full,compatible_iff])
    (by intro i x; simp [direct,table,get_prepare]) s
  rw [evaluate,h,liftBest,purchase,solve]
  simp only [Option.map_map,Function.comp_def,liftPlan]
  congr 2
  funext p
  exact Prod.ext (funext fun t => get_prepare P M _ t) rfl

end Incidence.ChargedRunner.Cache
