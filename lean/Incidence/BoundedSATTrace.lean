module

public import Incidence.BoundedSATCost
public import Incidence.SATSummary

@[expose] public section

namespace Incidence.BoundedSAT.Tree

open Std.Sat

structure Trace where
  candidateRows : Nat := 0
  clauseChecks : Nat := 0
  emptyClauseChecks : Nat := 0
  literalInspections : Nat := 0
  pairTests : Nat := 0
  bitComparisons : Nat := 0
  retainedRows : Nat := 0
  largestTable : Nat := 0
  peakRetainedBound : Nat := 0
  deriving Repr

def Trace.add (a b : Trace) : Trace where
  candidateRows := a.candidateRows + b.candidateRows
  clauseChecks := a.clauseChecks + b.clauseChecks
  emptyClauseChecks := a.emptyClauseChecks + b.emptyClauseChecks
  literalInspections := a.literalInspections + b.literalInspections
  pairTests := a.pairTests + b.pairTests
  bitComparisons := a.bitComparisons + b.bitComparisons
  retainedRows := a.retainedRows + b.retainedRows
  largestTable := max a.largestTable b.largestTable
  peakRetainedBound := max a.peakRetainedBound b.peakRetainedBound

/-- Scan until a predicate returns the stopping Boolean, accumulating its charges. -/
def scan (stop : Bool) (test : α → Bool × Trace) : List α → Bool × Trace
  | [] => (!stop, {})
  | a :: as =>
    let (answer, trace) := test a
    if answer == stop then (stop, trace)
    else
      let (rest, remaining) := scan stop test as
      (rest, trace.add remaining)

theorem scan_all (xs : List α) (test : α → Bool × Trace) :
    (scan false test xs).1 = xs.all (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases ht : test a with
    | mk answer trace => cases answer <;> simp [scan, ht, ih]

theorem scan_any (xs : List α) (test : α → Bool × Trace) :
    (scan true test xs).1 = xs.any (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases ht : test a with
    | mk answer trace => cases answer <;> simp [scan, ht, ih]

def observeClause (x : Assignment n) (c : CNF.Clause (Fin n)) : Bool × Trace :=
  let (ok, t) := scan true (fun (v, p) => (x v == p, { literalInspections := 1 })) c.literals
  (ok, { t with clauseChecks := 1, emptyClauseChecks := if c.literals.isEmpty then 1 else 0 })

theorem observeClause_ok (x : Assignment n) (c : CNF.Clause (Fin n)) :
    (observeClause x c).1 = c.eval x := by
  simpa [observeClause, SATSummary.eval_literals] using
    scan_any c.literals (fun (v, p) => (x v == p, { literalInspections := 1 }))

def observeLocal (cs : List (CNF.Clause (Fin n))) (x : Assignment n) : Bool × Trace :=
  scan false (observeClause x) cs

theorem observeLocal_ok (cs : List (CNF.Clause (Fin n))) (x : Assignment n) :
    (observeLocal cs x).1 = cs.all (CNF.Clause.eval x) := by
  simp [observeLocal, scan_all, observeClause_ok]

def observePair (keys : Bag n) (x y : Assignment n) : Bool × Trace :=
  let (ok, t) := scan false (fun v => (x v == y v, { bitComparisons := 1 })) keys
  (ok, { t with pairTests := 1 })

theorem observePair_ok (keys : Bag n) (x y : Assignment n) :
    (observePair keys x y).1 = compatible keys x y := by
  simpa [observePair, compatible] using
    scan_all keys (fun v => (x v == y v, { bitComparisons := 1 }))

def observeJoin (keys : Bag n) (child : List (Assignment n)) (x : Assignment n) :
    Bool × Trace := scan true (observePair keys x) child

theorem observeJoin_ok (keys : Bag n) (child : List (Assignment n)) (x : Assignment n) :
    (observeJoin keys child x).1 = child.any (compatible keys x) := by
  simp [observeJoin, scan_any, observePair_ok]

def observeFilter (test : α → Bool × Trace) : List α → List α × Trace
  | [] => ([], {})
  | a :: as =>
    let (ok, trace) := test a
    let (rest, other) := observeFilter test as
    (if ok then a :: rest else rest, trace.add other)

theorem observeFilter_rows (test : α → Bool × Trace) (xs : List α) :
    (observeFilter test xs).1 = xs.filter (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases ht : test a with
    | mk b t => cases b <;> simp [observeFilter, ht, ih]

def countedTable : Tree n → List (Assignment n) × Trace
  | .leaf b cs =>
    let candidates := rows b
    let (accepted, localTrace) := observeFilter (observeLocal cs) candidates
    (accepted, { localTrace with
      candidateRows := candidates.length
      retainedRows := accepted.length
      largestTable := accepted.length
      peakRetainedBound := accepted.length })
  | .fork b cs l r =>
    let (lt, ltrace) := l.countedTable
    let (rt, rtrace) := r.countedTable
    let lb := shared b l.bag
    let rb := shared b r.bag
    let candidates := rows b
    let (accepted, checks) := observeFilter (fun x =>
      scan false (fun test => test x) [observeLocal cs, observeJoin lb lt, observeJoin rb rt])
      candidates
    let trace := checks.add (ltrace.add rtrace)
    (accepted, { trace with
      candidateRows := trace.candidateRows + candidates.length
      retainedRows := trace.retainedRows + accepted.length
      largestTable := max trace.largestTable accepted.length
      peakRetainedBound := max ltrace.peakRetainedBound
        (lt.length + max rtrace.peakRetainedBound (rt.length + accepted.length)) })

theorem countedTable_rows (t : Tree n) : t.countedTable.1 = t.table := by
  induction t with
  | leaf b cs => simp [countedTable, table, observeFilter_rows, observeLocal_ok]
  | fork b cs l r ihl ihr =>
    simp [countedTable, table, observeFilter_rows, scan_all, observeLocal_ok, observeJoin_ok,
      ihl, ihr, Bool.and_assoc]

end Incidence.BoundedSAT.Tree
