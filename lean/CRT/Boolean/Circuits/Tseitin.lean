module

public import CRT.Boolean.Circuits.Core
public import Std.Sat.CNF.Sat

@[expose] public section

namespace Incidence.BooleanCircuit

open Std.Sat

def unitClause (v : V) (b : Bool) : CNF.Clause V := CNF.Clause.empty.add v b

def Node.clauses (v : V) : Node I V → List (CNF.Clause V)
  | .input _ => []
  | .constant b => [unitClause v b]
  | .and a b => [(unitClause a false |>.add b false).add v true,
      (unitClause a true).add v false, (unitClause b true).add v false]
  | .or a b => [(unitClause a true |>.add b true).add v false,
      (unitClause a false).add v true, (unitClause b false).add v true]
  | .not a => [(unitClause a true).add v true, (unitClause a false).add v false]

/-- Input vertices with the same input index are tied by the explicit input relation below. -/
def Node.Holds (s : V → Bool) (v : V) : Node I V → Prop
  | .input _ => True
  | row => s v = row.eval (fun _ => false) s

theorem Node.clauses_correct (row : Node I V) (s : V → Bool) (v : V) :
    (row.clauses v).all (CNF.Clause.eval s) = true ↔ row.Holds s v := by
  cases row with
  | input i => simp [clauses, Holds]
  | constant b => cases b <;> cases h : s v <;> simp [clauses, Holds, unitClause, eval, h]
  | and a b =>
    cases ha : s a <;> cases hb : s b <;> cases hv : s v <;>
      simp [clauses, Holds, unitClause, eval, ha, hb, hv]
  | or a b =>
    cases ha : s a <;> cases hb : s b <;> cases hv : s v <;>
      simp [clauses, Holds, unitClause, eval, ha, hb, hv]
  | not a =>
    cases ha : s a <;> cases hv : s v <;> simp [clauses, Holds, unitClause, eval, ha, hv]


def Node.inputIndex : Node I V → Option I
  | .input i => some i
  | _ => none

namespace Circuit

variable (C : Circuit m n)

/-- A single representative per used input index keeps alias constraints linear in the rows. -/
def inputRep (i : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun v => (C.row v).inputIndex == some i

theorem inputRep_spec {i : Fin m} {v : Fin n} (h : C.inputRep i = some v) :
    C.row v = .input i := by
  have hf : ((C.row v).inputIndex == some i) = true :=
    List.find?_some (p := fun u : Fin n => (C.row u).inputIndex == some i) h
  have he : (C.row v).inputIndex = some i :=
    beq_iff_eq.mp hf
  cases hr : C.row v <;> simp_all [Node.inputIndex]

theorem inputRep_exists {i : Fin m} {v : Fin n} (h : C.row v = .input i) :
    ∃ u, C.inputRep i = some u := by
  cases he : C.inputRep i with
  | some u => exact ⟨u, rfl⟩
  | none =>
    have hn := List.find?_eq_none.mp he v (List.mem_finRange _)
    simp [h, Node.inputIndex] at hn

def readInput (s : Fin n → Bool) (i : Fin m) : Bool :=
  ((C.inputRep i).map s).getD false

def rowClauses (v : Fin n) : List (CNF.Clause (Fin n)) :=
  match C.row v with
  | .input i =>
    match C.inputRep i with
    | none => []
    | some u => [(unitClause v false).add u true, (unitClause u false).add v true]
  | row => row.clauses v

theorem rowClauses_correct (s : Fin n → Bool) (v : Fin n) :
    (C.rowClauses v).all (CNF.Clause.eval s) = true ↔
      s v = (C.row v).eval (C.readInput s) s := by
  have hc := (C.row v).clauses_correct s v
  cases h : C.row v with
  | input i =>
    obtain ⟨u, hu⟩ := C.inputRep_exists h
    cases hv : s v <;> cases hs : s u <;>
      simp [rowClauses, h, hu, readInput, Node.eval, unitClause, hv, hs]
  | constant | and | or | not =>
    simpa [rowClauses, h, Node.Holds, Node.eval] using hc

def emitted (C : Circuit m n) : List (CNF.Clause (Fin n)) :=
  unitClause C.output true :: (List.finRange n).flatMap C.rowClauses

def cnf : CNF (Fin n) := ⟨C.emitted.toArray⟩

/-- The declared variable universe includes unused input wires even if no clause mentions them. -/
theorem variable_count : Fintype.card (Fin n) = n := Fintype.card_fin n

theorem cnf_correct (s : Fin n → Bool) :
    C.cnf.Sat s ↔ C.Equations (C.readInput s) s ∧ s C.output = true := by
  simp only [cnf, CNF.Sat, CNF.eval, emitted, List.all_toArray, List.all_cons,
    unitClause, CNF.Clause.eval_add, CNF.Clause.eval_empty, Bool.or_false,
    beq_true, Bool.and_eq_true, List.all_flatMap]
  rw [List.all_eq_true]
  have he : (∀ v ∈ List.finRange n, (C.rowClauses v).all (CNF.Clause.eval s) = true) ↔
      C.Equations (C.readInput s) s := by
    simp only [List.mem_finRange, true_implies, rowClauses_correct, Equations]
  rw [he, and_comm]

/-- Unused input indices place no condition on an assignment. -/
def Agrees (x : Fin m → Bool) (s : Fin n → Bool) : Prop :=
  ∀ v i, C.row v = .input i → s v = x i

theorem equations_iff_readInput (x : Fin m → Bool) (s : Fin n → Bool) :
    C.Equations x s ↔ C.Equations (C.readInput s) s ∧ C.Agrees x s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v
      have hv := h v
      cases hr : C.row v with
      | input i =>
        obtain ⟨u, hu⟩ := C.inputRep_exists hr
        have he := h u
        simp [C.inputRep_spec hu, Node.eval] at he
        simpa [hr, Node.eval, readInput, hu, he] using hv
      | constant | and | or | not => simpa [hr, Node.eval] using hv
    · intro v i hr
      simpa [hr, Node.eval] using h v
  · rintro ⟨h, ha⟩ v
    have hv := h v
    cases hr : C.row v with
    | input i => simpa [hr, Node.eval] using ha v i hr
    | constant | and | or | not => simpa [hr, Node.eval] using hv

theorem fixedInput_correct (x : Fin m → Bool) (s : Fin n → Bool) :
    (C.cnf.Sat s ∧ C.Agrees x s) ↔ C.Equations x s ∧ s C.output = true := by
  rw [C.cnf_correct, C.equations_iff_readInput x s]
  tauto

theorem fixedInput_unique (x : Fin m → Bool) :
    (∃! s, C.cnf.Sat s ∧ C.Agrees x s) ↔ C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs, _⟩
    obtain ⟨he, ho⟩ := (C.fixedInput_correct x s).mp hs
    rw [C.equations_unique he (C.assignment_equations x)] at ho
    exact ho
  · intro h
    refine ⟨C.assignment x, (C.fixedInput_correct x _).mpr ⟨C.assignment_equations x, h⟩, ?_⟩
    intro s hs
    exact C.equations_unique ((C.fixedInput_correct x s).mp hs).1 (C.assignment_equations x)

theorem fixedInput_exists (x : Fin m → Bool) :
    (∃ s, C.cnf.Sat s ∧ C.Agrees x s) ↔ C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨he, ho⟩ := (C.fixedInput_correct x s).mp hs
    rw [C.equations_unique he (C.assignment_equations x)] at ho
    exact ho
  · intro h
    exact ((C.fixedInput_unique x).mpr h).exists

theorem equisatisfiable :
    (∃ s, C.cnf.Sat s) ↔ ∃ x, C.outputValue x = true := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨he, ho⟩ := (C.cnf_correct s).mp hs
    rw [C.equations_unique he (C.assignment_equations _)] at ho
    exact ⟨_, ho⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, _⟩ := (C.fixedInput_unique x).mpr hx
    exact ⟨s, hs.1⟩

end Circuit

namespace Circuit

variable (C : Circuit m n)

theorem rowClauses_lengths (v : Fin n) :
    (C.rowClauses v).length ≤ 3 ∧
      ((C.rowClauses v).map CNF.Clause.size).sum ≤ 7 := by
  cases h : C.row v with
  | input i =>
    cases hi : C.inputRep i <;> simp [rowClauses, h, hi, unitClause]
  | constant | and | or | not => simp [rowClauses, h, Node.clauses, unitClause]

theorem emitted_bounds :
    C.emitted.length ≤ 3 * n + 1 ∧
      (C.emitted.map CNF.Clause.size).sum ≤ 7 * n + 1 := by
  have h (vs : List (Fin n)) :
      (vs.flatMap C.rowClauses).length ≤ 3 * vs.length ∧
      ((vs.flatMap C.rowClauses).map CNF.Clause.size).sum ≤ 7 * vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨hc, hl⟩ := C.rowClauses_lengths v
      obtain ⟨ihc, ihl⟩ := ih
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_append,
        List.sum_append]
      omega
  simpa [emitted, unitClause, Nat.add_comm 1] using h (List.finRange n)

end Circuit

end Incidence.BooleanCircuit
