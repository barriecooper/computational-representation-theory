module

public import Incidence.NativePost.PostReduction
public import Incidence.Execution.Observers.EventObserver

@[expose] public section

namespace NativePost.CNFCost

open Incidence.Instrumentation Incidence.BooleanCircuit Std.Sat

inductive Event
  | indices (n : Nat)
  | row
  | probe
  | input
  | clauses (n : Nat)
  deriving Repr

/-- One visit or record lookup per event; list enumeration and small clause
blocks also pay for their entries. An emitted clause has at most three literals. -/
def Event.charge : Event → Nat
  | .indices n => n + 1
  | .clauses n => 2 * n + 1
  | _ => 1

abbrev counter : EventObserver Event where
  State := Nat
  initial := 0
  observe n e := n + e.charge

def find (o : EventObserver Event) (p : A → Bool) : List A → o.State → Option A × o.State
  | [], s => (none, s)
  | a :: rest, s =>
    let next := o.observe s .probe
    if p a then (some a, next) else find o p rest next

@[simp] theorem find_result (o : EventObserver Event) (p : A → Bool) (rows : List A) (s : o.State) :
    (find o p rows s).1 = rows.find? p := by
  induction rows generalizing s with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : p a = true <;> simp [find, h, ih]

theorem find_bound (p : A → Bool) (rows : List A) (s : Nat) :
    (find counter p rows s).2 ≤ s + rows.length := by
  induction rows generalizing s with
  | nil => simp [find]
  | cons a rest ih =>
    by_cases h : p a = true
    · simp [find, h, counter, Event.charge]
    · have hi := ih (s + 1)
      change ((find counter p rest (s + 1)).2 : Nat) ≤ s + 1 + rest.length at hi
      change ((find counter p (a :: rest) s).2 : Nat) ≤ _
      unfold find
      rw [ite_eq_right h]
      exact hi.trans (by simp [Nat.add_left_comm, Nat.add_comm])

abbrev Output (o : EventObserver Event) (v : Nat) := List (CNF.Clause (Fin v)) × o.State

def buildRow (o : EventObserver Event) (C : Circuit n v)
    (indices : List (Fin v)) (j : Fin v) (s : o.State) : Output o v :=
  let next := o.observe s .row
  match C.row j with
  | .input i =>
    let (rep, tail) := find o (fun u => (C.row u).inputIndex == some i) indices next
    let emitted := match rep with
      | none => []
      | some u => [(unitClause j false).add u true, (unitClause u false).add j true]
    (emitted, o.observe tail (.clauses emitted.length))
  | row =>
    let emitted := row.clauses j
    (emitted, o.observe next (.clauses emitted.length))

theorem buildRow_result (o : EventObserver Event) (C : Circuit n v) (j : Fin v) (s : o.State) :
    (buildRow o C (List.finRange v) j s).1 = C.rowClauses j := by
  cases h : C.row j <;> simp [buildRow, Circuit.rowClauses, Circuit.inputRep, h]
  rfl

theorem buildRow_bound (C : Circuit n v) (indices : List (Fin v)) (j : Fin v) (s : Nat) :
    (buildRow counter C indices j s).2 ≤ s + indices.length + 8 := by
  cases h : C.row j with
  | input i =>
    let found := find counter (fun u => (C.row u).inputIndex == some i) indices (s + 1)
    have hp : (found.2 : Nat) ≤ s + 1 + indices.length := find_bound _ _ _
    unfold buildRow
    rw [h]
    change (found.2 : Nat) + Event.charge (.clauses ((match found.1 with
      | none => []
      | some u => [(unitClause j false).add u true, (unitClause u false).add j true]).length)) ≤ _
    cases found.1 with
    | none => exact (Nat.add_le_add_right hp 1).trans (by omega)
    | some u => exact (Nat.add_le_add_right hp 5).trans (by omega)
  | constant | not =>
    simp [buildRow, h, counter, Event.charge, Node.clauses]
    omega
  | and | or => simp [buildRow, h, counter, Event.charge, Node.clauses]

def putRows (o : EventObserver Event) (C : Circuit n v) (indices : List (Fin v))
    (rows : List (Fin v)) (s : Output o v) : Output o v :=
  rows.foldr (fun j tail =>
    let (emitted, observer) := buildRow o C indices j tail.2
    (emitted ++ tail.1, observer)) s

theorem putRows_result (o : EventObserver Event) (C : Circuit n v)
    (rows : List (Fin v)) (s : Output o v) :
    (putRows o C (List.finRange v) rows s).1 = rows.flatMap C.rowClauses ++ s.1 := by
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    have shift := buildRow_result o C j (putRows o C (List.finRange v) rows s).2
    change (buildRow o C (List.finRange v) j (putRows o C (List.finRange v) rows s).2).1 ++
      (putRows o C (List.finRange v) rows s).1 = _
    rw [shift, ih]
    simp [List.append_assoc]

theorem putRows_bound (C : Circuit n v) (indices rows : List (Fin v)) (s : Output counter v) :
    (putRows counter C indices rows s).2 ≤ s.2 + rows.length * (indices.length + 8) := by
  induction rows with
  | nil => simp [putRows]
  | cons j rows ih =>
    let tail := (putRows counter C indices rows s).2
    change ((buildRow counter C indices j tail).2 : Nat) ≤ _
    have h : ((buildRow counter C indices j tail).2 : Nat) ≤
        tail + indices.length + 8 := buildRow_bound _ _ _ _
    change (tail : Nat) ≤ _ at ih
    simp only [List.length_cons, Nat.succ_mul]
    exact h.trans ((Nat.add_le_add_right ih (indices.length + 8)).trans (by omega))

def addUnit (o : EventObserver Event) (C : Circuit n v) (x : Fin n → Bool)
    (j : Fin v) (s : Output o v) : Output o v :=
  let next := o.observe s.2 .row
  match C.row j with
  | .input i =>
    let paid := o.observe next .input
    (unitClause j (x i) :: s.1, o.observe paid (.clauses 1))
  | _ => (s.1, next)

theorem units_result (o : EventObserver Event) (C : Circuit n v) (x : Fin n → Bool)
    (rows : List (Fin v)) (s : Output o v) :
    (rows.foldr (addUnit o C x) s).1 =
      (rows.filterMap fun j => match C.row j with
        | .input i => some (unitClause j (x i))
        | _ => none) ++ s.1 := by
  induction rows with
  | nil => rfl
  | cons j rows ih =>
    cases h : C.row j <;> simp [addUnit, h, ih]

theorem units_bound (C : Circuit n v) (x : Fin n → Bool)
    (rows : List (Fin v)) (s : Output counter v) :
    (rows.foldr (addUnit counter C x) s).2 ≤ s.2 + 5 * rows.length := by
  induction rows with
  | nil => simp
  | cons j rows ih =>
    let tail := rows.foldr (addUnit counter C x) s
    have hb : (addUnit counter C x j tail).2 ≤ tail.2 + 5 := by
      cases h : C.row j <;> simp [addUnit, h, counter, Event.charge]
    change (tail.2 : Nat) ≤ (s.2 : Nat) + 5 * rows.length at ih
    change ((addUnit counter C x j tail).2 : Nat) ≤ (s.2 : Nat) + 5 * (rows.length + 1)
    change ((addUnit counter C x j tail).2 : Nat) ≤ (tail.2 : Nat) + 5 at hb
    exact hb.trans ((Nat.add_le_add_right ih 5).trans (by omega))

/-- Produce the actual clause list, including the output unit and word units.
Index enumeration is shared by the row traversal and representative scans. -/
def run (o : EventObserver Event) (C : Circuit n v) (x : Fin n → Bool) : Output o v :=
  let indices := List.finRange v
  let start := o.observe o.initial (.indices v)
  let units := indices.foldr (addUnit o C x) ([], start)
  let rows := putRows o C indices indices units
  (unitClause C.output true :: rows.1, o.observe rows.2 (.clauses 1))

theorem erasure (o : EventObserver Event) (C : Circuit n v) (x : Fin n → Bool) :
    (run o C x).1 = (fixed C x).clauses.toList := by
  rw [fixed_clauses]
  simp [run, putRows_result, units_result, inputUnits, Circuit.emitted]
  rfl

def envelope (v : Nat) : Nat := v * (v + 8) + 6 * v + 4

theorem charge_bound (C : Circuit n v) (x : Fin n → Bool) :
    (run counter C x).2 ≤ envelope v := by
  let indices := List.finRange v
  let start := counter.observe counter.initial (.indices v)
  let units := indices.foldr (addUnit counter C x) ([], start)
  have hu := units_bound C x indices ([], start)
  have hr := putRows_bound C indices indices units
  have len : indices.length = v := List.length_finRange
  change units.2 ≤ start + 5 * indices.length at hu
  have hs : start = v + 1 := Nat.zero_add _
  change (putRows counter C indices indices units).2 + 3 ≤ envelope v
  have hr' : (putRows counter C indices indices units).2 ≤ units.2 + v * (v + 8) := by
    simpa only [len] using hr
  have hu' : (units.2 : Nat) ≤ v + 1 + 5 * v := by
    simpa only [hs, len] using hu
  unfold envelope
  exact (Nat.add_le_add_right hr' 3).trans
    ((Nat.add_le_add_right (Nat.add_le_add_right hu' (v * (v + 8))) 3).trans (by omega))

#print axioms run
#print axioms erasure
#print axioms charge_bound

end NativePost.CNFCost
