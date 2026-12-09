module

public import CRT.SAT.Bounded.Cost
public import CRT.SAT.Bounded.ClauseSemantics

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

/-- Additive counters for the loops. Storage statistics use different aggregation. -/
inductive Counter
  | candidates | clauses | emptyClauses | literals | pairs | bits

def Counter.read : Counter → Trace → Nat
  | .candidates => Trace.candidateRows
  | .clauses => Trace.clauseChecks
  | .emptyClauses => Trace.emptyClauseChecks
  | .literals => Trace.literalInspections
  | .pairs => Trace.pairTests
  | .bits => Trace.bitComparisons

@[simp] theorem Counter.zero (m : Counter) : m.read {} = 0 := by cases m <;> rfl

@[simp] theorem Counter.add (m : Counter) (a b : Trace) :
    m.read (a.add b) = m.read a + m.read b := by cases m <;> rfl

/-- An early exit can only remove charges from the operand list. -/
theorem scan_charge (m : Counter) (stop : Bool) (test : α → Bool × Trace)
    (cap : α → Nat) (xs : List α) (h : ∀ x ∈ xs, m.read (test x).2 ≤ cap x) :
    m.read (scan stop test xs).2 ≤ (xs.map cap).sum := by
  induction xs with
  | nil => simp [scan]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases ht : test a with
    | mk ok trace =>
      simp only [ht] at ha
      simp only [scan, ht, List.map_cons, List.sum_cons]
      split
      · exact ha.trans (Nat.le_add_right ..)
      · simpa only [Prod.snd, Counter.add] using Nat.add_le_add ha hs

theorem filter_charge (m : Counter) (test : α → Bool × Trace) (cap : Nat)
    (xs : List α) (h : ∀ x ∈ xs, m.read (test x).2 ≤ cap) :
    m.read (observeFilter test xs).2 ≤ cap * xs.length := by
  induction xs with
  | nil => simp [observeFilter]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases ht : test a with
    | mk ok trace =>
      simp only [ht] at ha
      simp only [observeFilter, ht, List.length_cons, Nat.mul_succ, Counter.add]
      omega

def emptyClauses (cs : List (CNF.Clause (Fin n))) : Nat :=
  (cs.filter fun c => c.literals.isEmpty).length

private theorem emptyClauses_append (cs ds : List (CNF.Clause (Fin n))) :
    emptyClauses (cs ++ ds) = emptyClauses cs + emptyClauses ds := by
  simp [emptyClauses, List.filter_append]

private def literalStep (m : Counter) : Nat := match m with
  | .literals => 1
  | _ => 0

private def bitStep (m : Counter) : Nat := match m with
  | .bits => 1
  | _ => 0

private theorem sum_const (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  induction xs <;> simp_all [Nat.mul_succ, Nat.add_comm]

private def clauseCap (m : Counter) (c : CNF.Clause (Fin n)) : Nat := match m with
  | .clauses => 1
  | .emptyClauses => if c.literals.isEmpty then 1 else 0
  | .literals => c.size
  | _ => 0

private theorem observeClause_charge (m : Counter) (x : Assignment n)
    (c : CNF.Clause (Fin n)) :
    m.read (observeClause x c).2 ≤ clauseCap m c := by
  have h := scan_charge m true
    (fun (v, p) => (x v == p, { literalInspections := 1 }))
    (fun _ => literalStep m) c.literals (fun ⟨_, _⟩ _ => by cases m <;> exact Nat.le_refl _)
  rw [sum_const, CNF.Clause.length_literals] at h
  cases m <;> simp_all [observeClause, Counter.read, clauseCap, literalStep]

private def localCap (m : Counter) (cs : List (CNF.Clause (Fin n))) : Nat := match m with
  | .clauses => cs.length
  | .emptyClauses => emptyClauses cs
  | .literals => literals cs
  | _ => 0

private theorem sum_clauseCap (m : Counter) (cs : List (CNF.Clause (Fin n))) :
    (cs.map (clauseCap m)).sum = localCap m cs := by
  cases m with
  | emptyClauses =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      cases h : c.literals.isEmpty <;>
        simp_all [clauseCap, localCap, emptyClauses, Nat.add_comm]
  | literals => rfl
  | clauses => change (cs.map (fun _ => 1)).sum = cs.length
               rw [sum_const, Nat.one_mul]
  | candidates | pairs | bits =>
    change (cs.map (fun _ => 0)).sum = 0
    rw [sum_const, Nat.zero_mul]

private theorem observeLocal_charge (m : Counter) (cs : List (CNF.Clause (Fin n)))
    (x : Assignment n) : m.read (observeLocal cs x).2 ≤ localCap m cs := by
  rw [← sum_clauseCap]
  exact scan_charge m false _ _ cs (fun c _ => observeClause_charge m x c)

private def pairCap (m : Counter) (keys : Bag n) : Nat := match m with
  | .pairs => 1
  | .bits => keys.length
  | _ => 0

private theorem observePair_charge (m : Counter) (keys : Bag n) (x y : Assignment n) :
    m.read (observePair keys x y).2 ≤ pairCap m keys := by
  have h := scan_charge m false (fun v => (x v == y v, { bitComparisons := 1 }))
    (fun _ => bitStep m) keys (fun _ _ => by cases m <;> exact Nat.le_refl _)
  rw [sum_const] at h
  cases m <;> simp_all [observePair, Counter.read, pairCap, bitStep]

private theorem observeJoin_charge (m : Counter) (keys : Bag n)
    (child : List (Assignment n)) (x : Assignment n) :
    m.read (observeJoin keys child x).2 ≤ pairCap m keys * child.length := by
  rw [← sum_const child]
  exact scan_charge m true _ _ child (fun y _ => observePair_charge m keys x y)

private theorem fork_row_charge (m : Counter) (cs : List (CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt : List (Assignment n)) (x : Assignment n) :
    m.read (scan false (fun test => test x)
      [observeLocal cs, observeJoin lb lt, observeJoin rb rt]).2 ≤
      localCap m cs + pairCap m lb * lt.length + pairCap m rb * rt.length := by
  have hl := observeLocal_charge m cs x
  have hj := observeJoin_charge m lb lt x
  have hr := observeJoin_charge m rb rt x
  simp only [scan]
  split
  · change m.read (observeLocal cs x).2 ≤ _
    omega
  · split
    · simp only [Counter.add]
      omega
    · split <;> simp only [Counter.add, Counter.zero, Nat.add_zero] <;> omega

theorem localFilter_candidates (cs : List (CNF.Clause (Fin n)))
    (xs : List (Assignment n)) :
    (observeFilter (observeLocal cs) xs).2.candidateRows = 0 := by
  have h := filter_charge .candidates (observeLocal cs) (localCap .candidates cs) xs
    (fun x _ => observeLocal_charge .candidates cs x)
  simpa [Counter.read, localCap] using h

theorem forkFilter_candidates (cs : List (CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt xs : List (Assignment n)) :
    (observeFilter (fun x => scan false (fun test => test x)
      [observeLocal cs, observeJoin lb lt, observeJoin rb rt]) xs).2.candidateRows = 0 := by
  have h := filter_charge .candidates _ _ xs (fun x _ => fork_row_charge .candidates cs lb rb lt rt x)
  simpa [Counter.read, localCap, pairCap] using h

/-- Bounds for the actual short-circuit counters, with separate clause-level charges. -/
theorem countedTable_work (t : Tree n) (k : Nat) (h : t.width ≤ k) :
    t.countedTable.2.candidateRows = t.work.candidates ∧
    t.countedTable.2.literalInspections ≤ t.work.literalInspections ∧
    t.countedTable.2.pairTests ≤ t.work.pairTests ∧
    t.countedTable.2.bitComparisons ≤ t.work.bitComparisons ∧
    t.countedTable.2.clauseChecks ≤ t.clauses.length * 2 ^ k ∧
    t.countedTable.2.emptyClauseChecks ≤ emptyClauses t.clauses * 2 ^ k := by
  induction t with
  | leaf b cs =>
    have hrow : (rows b).length ≤ 2 ^ k := by
      rw [rows_length]
      exact Nat.pow_le_pow_right (by decide) h
    have cap (m : Counter) := filter_charge m (observeLocal cs) (localCap m cs)
      (rows b) (fun x _ => observeLocal_charge m cs x)
    have hc := (cap .clauses).trans (Nat.mul_le_mul_left _ hrow)
    have he := (cap .emptyClauses).trans (Nat.mul_le_mul_left _ hrow)
    exact ⟨rfl, cap .literals, by simpa [Counter.read, localCap, work, charge, countedTable] using cap .pairs,
      by simpa [Counter.read, localCap, work, charge, countedTable] using cap .bits, hc, he⟩
  | fork b cs l r ihl ihr =>
    obtain ⟨hb, hl, hr⟩ : b.length ≤ k ∧ l.width ≤ k ∧ r.width ≤ k := by
      simpa only [width, Nat.max_le] using h
    obtain ⟨lN, lL, lP, lB, lC, lE⟩ := ihl hl
    obtain ⟨rN, rL, rP, rB, rC, rE⟩ := ihr hr
    have hrow : (rows b).length ≤ 2 ^ k := by
      rw [rows_length]
      exact Nat.pow_le_pow_right (by decide) hb
    let lb := shared b l.bag
    let rb := shared b r.bag
    let lt := l.countedTable.1
    let rt := r.countedTable.1
    let check (x : Assignment n) := scan false (fun test => test x)
      [observeLocal cs, observeJoin lb lt, observeJoin rb rt]
    let chargeAt (m : Counter) := localCap m cs + pairCap m lb * lt.length +
      pairCap m rb * rt.length
    have cap (m : Counter) : m.read (observeFilter check (rows b)).2 ≤
        chargeAt m * (rows b).length :=
      filter_charge m check _ _ (fun x _ => fork_row_charge m cs lb rb lt rt x)
    have hn := cap .candidates
    have hL := cap .literals
    have hP := cap .pairs
    have hB := cap .bits
    have hC := (cap .clauses).trans (Nat.mul_le_mul_left _ hrow)
    have hE := (cap .emptyClauses).trans (Nat.mul_le_mul_left _ hrow)
    simp only [Counter.read, chargeAt, localCap, pairCap, Nat.zero_mul, Nat.zero_add,
      Nat.add_zero, Nat.one_mul] at hn hL hP hB hC hE
    have hlt : lt = l.table := countedTable_rows l
    have hrt : rt = r.table := countedTable_rows r
    simp only [hlt, hrt, Nat.add_mul] at hP hB
    change ((observeFilter check (rows b)).2.candidateRows +
      (l.countedTable.2.candidateRows + r.countedTable.2.candidateRows) +
      (rows b).length = _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [work, Work.add, charge, joinCharge, Nat.zero_add, Nat.add_zero]
      omega
    · change (observeFilter check (rows b)).2.literalInspections +
        (l.countedTable.2.literalInspections + r.countedTable.2.literalInspections) ≤ _
      simp only [work, Work.add, charge, joinCharge, Nat.zero_add, Nat.add_zero]
      omega
    · change (observeFilter check (rows b)).2.pairTests +
        (l.countedTable.2.pairTests + r.countedTable.2.pairTests) ≤ _
      simp only [work, Work.add, charge, joinCharge, Nat.zero_add, Nat.add_zero]
      rw [Nat.mul_comm l.table.length (rows b).length,
        Nat.mul_comm r.table.length (rows b).length] at hP
      omega
    · change (observeFilter check (rows b)).2.bitComparisons +
        (l.countedTable.2.bitComparisons + r.countedTable.2.bitComparisons) ≤ _
      simp only [work, Work.add, charge, joinCharge, Nat.zero_add, Nat.add_zero]
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm l.table.length (rows b).length,
        Nat.mul_comm r.table.length (rows b).length] at hB
      dsimp only [lb, rb] at hB
      omega
    · change (observeFilter check (rows b)).2.clauseChecks +
        (l.countedTable.2.clauseChecks + r.countedTable.2.clauseChecks) ≤ _
      simp only [clauses, List.length_append, Nat.add_mul]
      omega
    · change (observeFilter check (rows b)).2.emptyClauseChecks +
        (l.countedTable.2.emptyClauseChecks + r.countedTable.2.emptyClauseChecks) ≤ _
      simp only [clauses, emptyClauses_append, Nat.add_mul]
      omega

theorem countedTable_width (t : Tree n) (k : Nat) (h : t.width ≤ k) :
    t.countedTable.2.candidateRows ≤ t.nodes * 2 ^ k ∧
    t.countedTable.2.literalInspections ≤ literals t.clauses * 2 ^ k ∧
    t.countedTable.2.pairTests ≤ t.edges * 4 ^ k ∧
    t.countedTable.2.bitComparisons ≤ t.edges * (k * 4 ^ k) ∧
    t.countedTable.2.clauseChecks ≤ t.clauses.length * 2 ^ k ∧
    t.countedTable.2.emptyClauseChecks ≤ emptyClauses t.clauses * 2 ^ k := by
  obtain ⟨hn, hl, hp, hb, hc, he⟩ := countedTable_work t k h
  obtain ⟨wn, wl, wp, wb⟩ := t.work_bounds k h
  exact ⟨hn ▸ wn, hl.trans wl, hp.trans wp, hb.trans wb, hc, he⟩

theorem countedTable_logarithmic_width (t : Tree n) (size c : Nat) (hs : size ≠ 0)
    (h : t.width ≤ c * size.log2) :
    t.countedTable.2.candidateRows ≤ t.nodes * size ^ c ∧
    t.countedTable.2.literalInspections ≤ literals t.clauses * size ^ c ∧
    t.countedTable.2.pairTests ≤ t.edges * size ^ (c + c) ∧
    t.countedTable.2.bitComparisons ≤ t.edges * (t.width * size ^ (c + c)) ∧
    t.countedTable.2.clauseChecks ≤ t.clauses.length * size ^ c ∧
    t.countedTable.2.emptyClauseChecks ≤ emptyClauses t.clauses * size ^ c := by
  obtain ⟨hn, hl, hp, hb, hc, he⟩ := countedTable_work t _ (Nat.le_refl _)
  obtain ⟨wn, wl, wp, wb⟩ := t.logarithmic_width_bounds size c hs h
  have hw : 2 ^ t.width ≤ size ^ c := calc
    _ ≤ 2 ^ (c * size.log2) := Nat.pow_le_pow_right (by decide) h
    _ = (2 ^ size.log2) ^ c := Nat.pow_mul' ..
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_log2 hs).mp (Nat.le_refl _)) _
  exact ⟨hn ▸ wn, hl.trans wl, hp.trans wp, hb.trans wb,
    hc.trans (Nat.mul_le_mul_left _ hw), he.trans (Nat.mul_le_mul_left _ hw)⟩

end Incidence.BoundedSAT.Tree
