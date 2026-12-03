module

public import Incidence.BoundedSATTrace

public section

namespace Incidence.BoundedSAT.Tree

open Std.Sat Incidence.Instrumentation ObserverKernel

/-- Additive operation counters for the shared kernel. -/
structure Counts where
  candidateRows : Nat := 0
  clauseChecks : Nat := 0
  emptyClauseChecks : Nat := 0
  literalInspections : Nat := 0
  pairTests : Nat := 0
  bitComparisons : Nat := 0
  deriving DecidableEq, Repr

def Counter.readCounts : Counter → Counts → Nat
  | .candidates => Counts.candidateRows
  | .clauses => Counts.clauseChecks
  | .emptyClauses => Counts.emptyClauseChecks
  | .literals => Counts.literalInspections
  | .pairs => Counts.pairTests
  | .bits => Counts.bitComparisons

@[simp] theorem Counter.readCounts_zero (m : Counter) : m.readCounts {} = 0 := by
  cases m <;> rfl

abbrev countObserver : EventObserver Event where
  State := Counts
  initial := {}
  observe t
    | .candidate => { t with candidateRows := t.candidateRows + 1 }
    | .clause empty => { t with
        clauseChecks := t.clauseChecks + 1
        emptyClauseChecks := t.emptyClauseChecks + (if empty then 1 else 0) }
    | .literal => { t with literalInspections := t.literalInspections + 1 }
    | .pair => { t with pairTests := t.pairTests + 1 }
    | .bit => { t with bitComparisons := t.bitComparisons + 1 }

private theorem scanWith_count (m : Counter) (stop : Bool)
    (test : α → Counts → Bool × Counts) (spec : α → Bool × Trace)
    (answer : ∀ a s, (test a s).1 = (spec a).1)
    (charge : ∀ a s, m.readCounts (test a s).2 = m.readCounts s + m.read (spec a).2)
    (xs : List α) (s : Counts) :
    m.readCounts (scanWith stop test xs s).2 = m.readCounts s + m.read (scan stop spec xs).2 := by
  induction xs generalizing s with
  | nil => simp [scanWith, scan]
  | cons a as ih =>
    have ha := answer a s
    have hc := charge a s
    cases ht : test a s with
    | mk b next =>
      cases hs : spec a with
      | mk c delta =>
        simp only [ht, hs] at ha hc
        subst c
        by_cases hb : b == stop
        · simpa [scanWith, scan, ht, hs, hb] using hc
        · simp [scanWith, scan, ht, hs, hb, ih, hc, Nat.add_assoc]

private theorem scan_zero (m : Counter) (stop : Bool) (test : α → Bool × Trace)
    (xs : List α) (h : ∀ a, m.read (test a).2 = 0) :
    m.read (scan stop test xs).2 = 0 := by
  have bound := scan_charge m stop test (fun _ => 0) xs (fun a _ => (h a).le)
  have total : (xs.map (fun _ => 0)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp
  exact Nat.eq_zero_of_le_zero (total ▸ bound)

private theorem clauseWith_count (m : Counter) (x : Assignment n)
    (c : CNF.Clause (Fin n)) (s : Counts) :
    m.readCounts (clauseWith countObserver x c s).2 =
      m.readCounts s + m.read (observeClause x c).2 := by
  unfold clauseWith observeClause
  rw [scanWith_count m true _ (fun (v, p) => (x v == p, { literalInspections := 1 }))
    (by rintro ⟨v, p⟩ s; rfl) (by rintro ⟨v, p⟩ s; cases m <;> simp [Counter.readCounts, Counter.read])]
  have hc := scan_zero .clauses true
    (fun (v, p) => (x v == p, { literalInspections := 1 })) c.literals (fun _ => rfl)
  have he := scan_zero .emptyClauses true
    (fun (v, p) => (x v == p, { literalInspections := 1 })) c.literals (fun _ => rfl)
  simp only [Counter.read] at hc he
  cases m <;> simp [Counter.readCounts, Counter.read, hc, he]

private theorem pairWith_count (m : Counter) (keys : Bag n) (x y : Assignment n)
    (s : Counts) :
    m.readCounts (pairWith countObserver keys x y s).2 =
      m.readCounts s + m.read (observePair keys x y).2 := by
  unfold pairWith observePair
  rw [scanWith_count m false (fun v state => (x v == y v, countObserver.observe state .bit)) (fun v => (x v == y v, { bitComparisons := 1 }))
    (fun _ _ => rfl) (by intros; cases m <;> simp [Counter.readCounts, Counter.read])]
  have hp := scan_zero .pairs false
    (fun v => (x v == y v, { bitComparisons := 1 })) keys (fun _ => rfl)
  simp only [Counter.read] at hp
  cases m <;> simp [Counter.readCounts, Counter.read, hp]

private theorem localWith_count (m : Counter) (cs : List (CNF.Clause (Fin n)))
    (x : Assignment n) (s : Counts) :
    m.readCounts (localWith countObserver cs x s).2 = m.readCounts s + m.read (observeLocal cs x).2 :=
  scanWith_count m false _ _ (fun c state => by rw [clauseWith_ok, observeClause_ok])
    (clauseWith_count m x) _ _

private theorem joinWith_count (m : Counter) (keys : Bag n) (child : List (Assignment n))
    (x : Assignment n) (s : Counts) :
    m.readCounts (joinWith countObserver keys child x s).2 =
      m.readCounts s + m.read (observeJoin keys child x).2 :=
  scanWith_count m true _ _ (fun y state => by rw [pairWith_ok, observePair_ok])
    (pairWith_count m keys x) _ _

private theorem forkWith_count (m : Counter) (cs : List (CNF.Clause (Fin n)))
    (lb rb : Bag n) (lt rt : List (Assignment n)) (x : Assignment n) (s : Counts) :
    m.readCounts (forkWith countObserver cs lb rb lt rt x s).2 =
      m.readCounts s + m.read (scan false (fun test => test x)
        [observeLocal cs, observeJoin lb lt, observeJoin rb rt]).2 := by
  have hl := localWith_count m cs x s
  have hla : (localWith countObserver cs x s).1 = (observeLocal cs x).1 := by
    rw [localWith_ok, observeLocal_ok]
  cases h₁ : localWith countObserver cs x s with
  | mk ok next =>
    cases h₂ : observeLocal cs x with
    | mk a delta =>
      simp only [h₁, h₂] at hl hla
      subst a
      cases ok
      · simpa [forkWith, scanWith, scan, h₁, h₂] using hl
      · have hj := joinWith_count m lb lt x next
        have hja : (joinWith countObserver lb lt x next).1 = (observeJoin lb lt x).1 := by
          rw [joinWith_ok, observeJoin_ok]
        cases h₃ : joinWith countObserver lb lt x next with
        | mk ok after =>
          cases h₄ : observeJoin lb lt x with
          | mk a other =>
            simp only [h₃, h₄] at hj hja
            subst a
            cases ok
            · simp [forkWith, scanWith, scan, h₁, h₂, h₃, h₄, hj, hl, Nat.add_assoc]
            · have hr := joinWith_count m rb rt x after
              cases h₅ : joinWith countObserver rb rt x after with
              | mk ok final =>
                cases h₆ : observeJoin rb rt x with
                | mk a last =>
                  simp only [h₅, h₆] at hr
                  cases ok <;> cases a <;>
                    simp [forkWith, scanWith, scan, h₁, h₂, h₃, h₄, h₅, h₆,
                      hr, hj, hl, Nat.add_assoc]

private def candidateCharge : Counter → Nat
  | .candidates => 1
  | _ => 0

private theorem filterWith_count (m : Counter)
    (test : α → Counts → Bool × Counts) (spec : α → Bool × Trace)
    (charge : ∀ a s, m.readCounts (test a s).2 = m.readCounts s + m.read (spec a).2)
    (xs : List α) (s : Counts) :
    m.readCounts (filterWith (fun a state => test a (countObserver.observe state .candidate)) xs s).2 =
      m.readCounts s + m.read (observeFilter spec xs).2 + xs.length * candidateCharge m := by
  induction xs generalizing s with
  | nil => simp [filterWith, observeFilter]
  | cons a as ih =>
    have hc := charge a (countObserver.observe s .candidate)
    have step : m.readCounts (countObserver.observe s .candidate) = m.readCounts s + candidateCharge m := by
      cases m <;> rfl
    rw [step] at hc
    cases ht : test a (countObserver.observe s .candidate) with
    | mk b next =>
      cases hs : spec a with
      | mk c delta =>
        simp only [ht, hs] at hc
        simp only [filterWith, observeFilter, ht, hs, ih, hc, Counter.add, List.length_cons,
          Nat.add_mul, Nat.one_mul]
        ac_rfl

private theorem tableWith_count (m : Counter) (t : Tree n) (s : Counts) :
    m.readCounts (tableWith countObserver t s).2 = m.readCounts s + m.read t.countedTable.2 := by
  induction t generalizing s with
  | leaf b cs =>
    simp only [tableWith, countedTable]
    rw [filterWith_count m _ _ (localWith_count m cs)]
    cases m <;> simp [Counter.readCounts, Counter.read, candidateCharge, localFilter_candidates]
  | fork b cs l r ihl ihr =>
    simp only [tableWith, countedTable]
    rw [filterWith_count m _ _ (forkWith_count m cs _ _ _ _), ihr, ihl]
    simp only [tableWith_rows, countedTable_rows]
    cases m <;> simp [Counter.readCounts, Counter.read, candidateCharge, Trace.add, forkFilter_candidates,
      Nat.add_assoc, Nat.add_comm]

def observedCounts (t : Tree n) : List (Assignment n) × Counts :=
  t.runWithObserver countObserver

theorem observedCounts_eq (t : Tree n) (m : Counter) :
    m.readCounts t.observedCounts.2 = m.read t.countedTable.2 := by
  simpa [observedCounts, runWithObserver] using tableWith_count m t ({} : Counts)

def observedTrace (t : Tree n) : List Event :=
  (t.runWithObserver (EventObserver.trace Event)).2.reverse

theorem observedCounts_work (t : Tree n) (k : Nat) (h : t.width ≤ k) :
    t.observedCounts.2.candidateRows = t.work.candidates ∧
    t.observedCounts.2.literalInspections ≤ t.work.literalInspections ∧
    t.observedCounts.2.pairTests ≤ t.work.pairTests ∧
    t.observedCounts.2.bitComparisons ≤ t.work.bitComparisons ∧
    t.observedCounts.2.clauseChecks ≤ t.clauses.length * 2 ^ k ∧
    t.observedCounts.2.emptyClauseChecks ≤ emptyClauses t.clauses * 2 ^ k := by
  have same (m : Counter) := t.observedCounts_eq m
  have hc := same .candidates
  have hcl := same .clauses
  have he := same .emptyClauses
  have hl := same .literals
  have hp := same .pairs
  have hb := same .bits
  simp only [Counter.readCounts, Counter.read] at hc hcl he hl hp hb
  simpa only [hc, hcl, he, hl, hp, hb] using t.countedTable_work k h

theorem observedCounts_width (t : Tree n) (k : Nat) (h : t.width ≤ k) :
    t.observedCounts.2.candidateRows ≤ t.nodes * 2 ^ k ∧
    t.observedCounts.2.literalInspections ≤ literals t.clauses * 2 ^ k ∧
    t.observedCounts.2.pairTests ≤ t.edges * 4 ^ k ∧
    t.observedCounts.2.bitComparisons ≤ t.edges * (k * 4 ^ k) ∧
    t.observedCounts.2.clauseChecks ≤ t.clauses.length * 2 ^ k ∧
    t.observedCounts.2.emptyClauseChecks ≤ emptyClauses t.clauses * 2 ^ k := by
  have same (m : Counter) := t.observedCounts_eq m
  have hc := same .candidates
  have hcl := same .clauses
  have he := same .emptyClauses
  have hl := same .literals
  have hp := same .pairs
  have hb := same .bits
  simp only [Counter.readCounts, Counter.read] at hc hcl he hl hp hb
  simpa only [hc, hcl, he, hl, hp, hb] using t.countedTable_width k h

theorem observedCounts_logarithmic_width (t : Tree n) (size c : Nat) (hs : size ≠ 0)
    (h : t.width ≤ c * size.log2) :
    t.observedCounts.2.candidateRows ≤ t.nodes * size ^ c ∧
    t.observedCounts.2.literalInspections ≤ literals t.clauses * size ^ c ∧
    t.observedCounts.2.pairTests ≤ t.edges * size ^ (c + c) ∧
    t.observedCounts.2.bitComparisons ≤ t.edges * (t.width * size ^ (c + c)) ∧
    t.observedCounts.2.clauseChecks ≤ t.clauses.length * size ^ c ∧
    t.observedCounts.2.emptyClauseChecks ≤ emptyClauses t.clauses * size ^ c := by
  have same (m : Counter) := t.observedCounts_eq m
  have hc := same .candidates
  have hcl := same .clauses
  have he := same .emptyClauses
  have hl := same .literals
  have hp := same .pairs
  have hb := same .bits
  simp only [Counter.readCounts, Counter.read] at hc hcl he hl hp hb
  simpa only [hc, hcl, he, hl, hp, hb] using t.countedTable_logarithmic_width size c hs h

end Incidence.BoundedSAT.Tree
