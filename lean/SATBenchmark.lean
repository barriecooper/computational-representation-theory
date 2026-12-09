import CRT.Controls.SAT.Bounded
import CRT.SAT.Bounded.Observers
import CRT.SAT.Bounded.Summaries
import Std.Sat.CNF.Relabel
import CRT.Execution.Observers.EventStaging

open Incidence.BoundedSAT Incidence.Instrumentation Std.Sat

structure Case where
  label : String
  n : Nat
  tree : Tree n
  expected : Bool

def synthetic (label : String) (height width : Nat) (dense unsat : Bool) (compact : Bool := false) : Case :=
  let n := if compact && dense then max 1 width else (height + 1) * width + 1
  let var (i : Nat) : Fin n := ⟨i % n, Nat.mod_lt _ (by dsimp [n]; split <;> omega)⟩
  let bag (i : Nat) := (List.range width).map fun j =>
    var (if dense || j == 0 then j else i * width + j)
  let pin := CNF.Clause.unit (var 0) true
  let opposite := CNF.Clause.unit (var 0) false
  let start := Tree.leaf (bag 0) (if unsat then [pin, opposite] else [pin])
  let tree := (List.range height).foldl
    (fun t i => .fork (bag (i + 1)) [pin] t (.leaf [] [])) start
  ⟨label, n, tree, !unsat⟩

def equalityCase (k : Nat) : Case :=
  let relabel : Fin k ⊕ Fin k → Fin (k + k) := Sum.elim (Fin.castAdd k) (Fin.natAdd k)
  let cnf := (Incidence.SATSummary.equalityCNF k).relabel relabel
  ⟨"equality", k + k, .leaf (List.finRange (k + k)) cnf.clauses.toList, true⟩

def cases : List Case :=
  [synthetic "nodes_small" 3 5 true false,
   synthetic "nodes_medium" 15 5 true false,
   synthetic "nodes_large" 63 5 true false,
   synthetic "compact_nodes_small" 3 5 true false true,
   synthetic "compact_nodes_medium" 15 5 true false true,
   synthetic "compact_nodes_large" 63 5 true false true,
   synthetic "sparse_small" 3 3 false false,
   synthetic "width_small" 7 3 true false,
   synthetic "width_medium" 7 6 true false,
   synthetic "width_large" 7 9 true false,
   synthetic "sparse_overlap" 7 6 false false,
   synthetic "dense_unsat" 7 6 true true,
   ⟨"parity_sat", 4, Examples.parityCycle false, true⟩,
   ⟨"parity_unsat", 4, Examples.parityCycle true, false⟩,
   ⟨"empty_formula", 0, .leaf [] [], true⟩,
   ⟨"empty_clause", 0, .leaf [] [CNF.Clause.empty], false⟩,
   ⟨"tseitin_sat", 5, Examples.tseitinTree (Incidence.BooleanCircuit.Examples.sharing false), true⟩,
   ⟨"tseitin_unsat", 4, Examples.tseitinTree Incidence.BooleanCircuit.Examples.contradiction, false⟩,
   equalityCase 4]

@[noinline] def timed (run : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := run ()
  let stop ← IO.monoNanosNow
  return (result, stop - start)

structure Phases where
  intersections : Nat := 0
  rows : Nat := 0
  localFiltering : Nat := 0
  joins : Nat := 0

def Phases.add (a b : Phases) : Phases :=
  ⟨a.intersections + b.intersections, a.rows + b.rows,
   a.localFiltering + b.localFiltering, a.joins + b.joins⟩

def timedTable : Tree n → IO (List (Assignment n) × Phases)
  | .leaf b cs => do
    let (rows, rowTime) ← timed fun _ => Tree.rows b
    let (filtered, localTime) ← timed fun _ => rows.filter fun x => cs.all (CNF.Clause.eval x)
    return (filtered, { rows := rowTime, localFiltering := localTime })
  | .fork b cs l r => do
    let (lt, lp) ← timedTable l
    let (rt, rp) ← timedTable r
    let ((lb, rb), sharedTime) ← timed fun _ => (Tree.shared b l.bag, Tree.shared b r.bag)
    let (rows, rowTime) ← timed fun _ => Tree.rows b
    let (filtered, localTime) ← timed fun _ => rows.filter fun x => cs.all (CNF.Clause.eval x)
    let (joined, joinTime) ← timed fun _ => filtered.filter fun x =>
      lt.any (Tree.compatible lb x) && rt.any (Tree.compatible rb x)
    return (joined, (lp.add rp).add ⟨sharedTime, rowTime, localTime, joinTime⟩)

def brute (t : Tree n) (vs : Bag n) : Bool :=
  let cs := t.clauses
  (Tree.rows vs).any fun x => cs.all (CNF.Clause.eval x)

def result (b : Bool) : String := if b then "SAT" else "UNSAT"

def counterOrder : List Tree.Counter := [.candidates, .clauses, .emptyClauses, .literals, .pairs, .bits]

def counters (t : Tree.Trace) : List Nat := counterOrder.map (·.read t)

def observedCounters (t : Tree.Counts) : List Nat := counterOrder.map (·.readCounts t)

def legacyDecide (t : Tree n) : Bool := !t.table.isEmpty

def runCase (c : Case) (trials : Nat) : IO Unit := do
  let t := c.tree
  unless t.validCheck && t.decideSAT == c.expected do
    throw (IO.userError s!"Invalid case or unexpected answer: {c.label}")
  let (observed, trace) := t.countedTable
  unless !observed.isEmpty == c.expected do
    throw (IO.userError s!"Observer disagrees: {c.label}")
  let (rows, (online, events)) :=
    t.runWithObserver (Tree.countObserver.product (EventObserver.trace Tree.Event))
  unless rows.length == observed.length && observedCounters online == counters trace &&
      events.reverse == t.observedTrace &&
      observedCounters (events.reverse.foldl Tree.countObserver.observe Tree.countObserver.initial) ==
        observedCounters online do
    throw (IO.userError s!"Product observer or trace disagrees: {c.label}")
  let budget := t.work
  unless trace.candidateRows == budget.candidates &&
      trace.literalInspections ≤ budget.literalInspections &&
      trace.pairTests ≤ budget.pairTests && trace.bitComparisons ≤ budget.bitComparisons do
    throw (IO.userError s!"Observer counts exceed loop capacities: {c.label}")
  let vs := t.vars.eraseDups
  let clockSamples ← (List.range 128).mapM fun _ => do
    let a ← IO.monoNanosNow
    let b ← IO.monoNanosNow
    return b - a
  let clockStep := ((clockSamples.filter (· > 0)).mergeSort).headD 0
  for trial in [:trials + 2] do
    let (valid, validation) ← timed fun _ => t.validCheck
    let (previous, legacyTotal) ← timed fun _ => legacyDecide t
    let (answer, total) ← timed fun _ => t.decideSAT
    let ((oldRows, oldCounts), legacyCountTime) ← timed fun _ => t.countedTable
    let ((newRows, newCounts), countTime) ← timed fun _ => t.observedCounts
    unless previous == answer && oldRows.length == newRows.length &&
        counters oldCounts == observedCounters newCounts && observedCounters newCounts == counters trace do
      throw (IO.userError s!"Timed counts disagree: {c.label}")
    let (validatedAnswer, validatedTotal) ← timed fun _ => t.validCheck && t.decideSAT
    let (table, phase) ← timedTable t
    let (root, rootTime) ← timed fun _ => !table.isEmpty
    unless valid && answer == c.expected && root == answer && validatedAnswer == answer do
      throw (IO.userError s!"Timed pass disagrees: {c.label}")
    let bruteTime ← if vs.length ≤ 12 then do
        let (check, elapsed) ← timed fun _ => brute t vs
        unless check == answer do throw (IO.userError s!"Brute force disagrees: {c.label}")
        pure (toString elapsed)
      else pure ""
    if trial ≥ 2 then
      IO.println (String.intercalate "," [
        c.label, toString (trial - 1), result answer, toString t.nodes, toString t.width,
        toString c.n, toString vs.length, toString validation, toString legacyTotal, toString total, toString legacyCountTime,
        toString countTime, toString validatedTotal, toString phase.intersections, toString phase.rows,
        toString phase.localFiltering, toString phase.joins, toString rootTime, bruteTime,
        toString trace.candidateRows, toString trace.clauseChecks, toString trace.emptyClauseChecks,
        toString trace.literalInspections, toString trace.pairTests, toString trace.bitComparisons,
        toString trace.retainedRows, toString trace.largestTable,
        toString trace.peakRetainedBound, toString clockStep])

/-- Alternate order for each pair so both paths run first equally often. -/
def timedPair (reverseOrder : Bool) (a : Unit → α) (b : Unit → β) :
    IO ((α × Nat) × (β × Nat)) := do
  if reverseOrder then
    let y ← timed b
    let x ← timed a
    return (x, y)
  else
    let x ← timed a
    let y ← timed b
    return (x, y)

def comparisonRow (name : String) (trial : Nat) (pair : String)
    (reverseOrder : Bool) (a b : Nat) : IO Unit :=
  if trial < 2 then pure () else
    IO.println s!"{name},{trial - 1},{pair},{reverseOrder},{a},{b}"

private def stagedIteration : StagedStep Nat (Nat × List Nat) where
  next n := some (n + 1)
  emit n _ := (n, (List.range 24).map (n + ·))

private def projectEven (event : Nat × List Nat) : Option Nat :=
  if event.1 % 2 == 0 then some event.1 else none

private def stagedEven : stagedIteration.Projection projectEven where
  emit n _ := if n % 2 == 0 then some n else none
  correct _ _ _ := rfl

private abbrev sumEvents : EventObserver Nat :=
  ⟨Nat, 0, (· + ·)⟩

def stagedComparison : IO Unit := do
  for trial in [:10] do
    let swap := trial % 2 == 1
    let fuel := 10000
    let ((afterProjection, ta), (earlyProjection, tb)) ← timedPair swap
      (fun _ => runObserved stagedIteration.step (sumEvents.project projectEven) fuel 0 0)
      (fun _ => runObserved stagedEven.step (sumEvents.project id) fuel 0 0)
    unless afterProjection == earlyProjection && afterProjection.1 == fuel do
      throw (IO.userError "Selective projection disagrees")
    comparisonRow "staged_iteration" trial "post_projection_vs_selective" swap ta tb
    let (((observed, _), tc), (erased, td)) ← timedPair swap
      (fun _ => runObserved stagedIteration.step (EventObserver.noOp _) fuel 0 ())
      (fun _ => StagedStep.runErased stagedIteration.next fuel 0)
    unless observed == erased && erased == fuel do
      throw (IO.userError "Staged erasure disagrees")
    comparisonRow "staged_iteration" trial "rich_noop_vs_erased" swap tc td

def observerComparison : IO Unit := do
  IO.println "case,trial,pair,reversed,first_variant_ns,second_variant_ns"
  for c in cases do
    let t := c.tree
    unless t.validCheck do throw (IO.userError s!"Invalid case: {c.label}")
    for trial in [:10] do
      let swap := trial % 2 == 1
      let ((a, ta), (b, tb)) ← timedPair swap (fun _ => legacyDecide t) (fun _ => t.decideSAT)
      unless a == c.expected && a == b do
        throw (IO.userError s!"Decision disagrees: {c.label}")
      comparisonRow c.label trial "legacy_vs_noop" swap ta tb
      let (((rows, counts), tc), ((bothRows, bothCounts, events), tp)) ← timedPair swap
        (fun _ => t.observedCounts)
        (fun _ => t.runWithObserver (Tree.countObserver.product (EventObserver.trace Tree.Event)))
      unless rows.length == bothRows.length && observedCounters counts == observedCounters bothCounts &&
          observedCounters (events.reverse.foldl Tree.countObserver.observe Tree.countObserver.initial)
            == observedCounters counts do
        throw (IO.userError s!"Product disagrees: {c.label}")
      comparisonRow c.label trial "count_vs_product_trace" swap tc tp
  let step (n : Nat) : AlgorithmStep Nat Nat := .event (n + 1) n
  for trial in [:10] do
    let swap := trial % 2 == 1
    let fuel := 100000
    let ((a, ta), ((b, _), tb)) ← timedPair swap
      (fun _ => runPlain step fuel 0)
      (fun _ => runObserved step (EventObserver.noOp Nat) fuel 0 ())
    unless a == fuel && a == b do throw (IO.userError "Iterative result disagrees")
    comparisonRow "iterate" trial "legacy_vs_noop" swap ta tb
    let (((_, count), tc), ((_, (both, events)), tp)) ← timedPair swap
      (fun _ => runObserved step (transitionCount Nat) fuel 0 0)
      (fun _ => runObserved step ((transitionCount Nat).product (EventObserver.trace Nat))
        fuel 0 (0, []))
    unless count == fuel && count == both && count == events.length do
      throw (IO.userError "Iterative count disagrees")
    comparisonRow "iterate" trial "count_vs_product_trace" swap tc tp
  stagedComparison

def main (args : List String) : IO Unit := do
  if args == ["--observer-comparison"] then return ← observerComparison
  IO.println ("case,trial,result,nodes,width,declared_variables,active_variables,validation_ns,legacy_solver_ns,total_solver_ns,legacy_count_ns,observer_count_ns,validated_solver_ns,intersections_ns," ++
    "rows_ns,local_filter_ns,joins_ns,root_ns,brute_ns,candidates,clause_checks,empty_clause_checks," ++
    "literal_inspections,pair_tests,bit_comparisons,retained_rows,largest_table,peak_retained_bound,observed_clock_step_ns")
  for c in cases do
    runCase c 7
