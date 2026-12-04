import TableauCNF

namespace FixedTableauCNF

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open CircuitTransport TableauCNF

theorem transport_input_iff (wf : Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs)
    (out : Nat) (hout : out < n + gs.length) (v : Fin (n + gs.length)) (i : Fin n) :
    (transport wf out hout).row v = .input i ↔ v = Fin.castAdd gs.length i := by
  constructor
  · intro h
    change row wf v = .input i at h
    unfold row at h
    split at h
    · cases h
      exact Fin.ext rfl
    · let j : Fin gs.length := ⟨v.val - n, by have := v.isLt; omega⟩
      change gateRow gs[j].1 (operand wf j) = .input i at h
      have noInput (op : Op) (args : Fin (Cslib.Circuits.Boolean.signature.Arity op) →
          Fin (n + gs.length)) : gateRow op args ≠ Node.input i := by
        cases op <;> simp [gateRow]
      exact (noInput _ _ h).elim
  · rintro rfl
    exact row_input wf i

theorem transport_agrees_prefix
    (wf : Program.IsCodeFrom Cslib.Circuits.Boolean.signature n 0 gs)
    (out : Nat) (hout : out < n + gs.length) (x : Fin n → Bool) (s : Fin (n + gs.length) → Bool) :
    (transport wf out hout).Agrees x s ↔ ∀ i, s (Fin.castAdd gs.length i) = x i := by
  constructor
  · intro h i
    exact h _ i (row_input _ i)
  · intro h v i hv
    rw [(transport_input_iff _ _ _ _ _).mp hv]
    exact h i

theorem agrees_prefix (m : Table q 2) (n f : Nat) (x : Fin n → Bool)
    (s : Fin (wireCount m n f) → Bool) :
    (machineCircuit m n f).Agrees x s ↔
      ∀ i, s (Fin.castAdd (gates (WritableTransport.machine m f) n (2 * n + f + 3)).length i) = x i :=
  transport_agrees_prefix _ _ _ x s

/-- Emit one unit per input position, in prefix order, independently of the gates. -/
def inputUnits (extra : Nat) (x : Fin n → Bool) : List (CNF.Clause (Fin (n + extra))) :=
  (List.finRange n).map fun i => unitClause (Fin.castAdd extra i) (x i)

theorem inputUnits_sat (extra : Nat) (x : Fin n → Bool) (s : Fin (n + extra) → Bool) :
    (CNF.mk (inputUnits extra x).toArray).Sat s ↔
      ∀ i, s (Fin.castAdd extra i) = x i := by
  simp [CNF.Sat, CNF.eval, inputUnits, List.all_eq_true, unitClause, CNF.Clause.eval_add,
    CNF.Clause.eval_empty]

noncomputable def fixedFormula (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    CNF (Fin (wireCount m n f)) :=
  formula m n f ++ CNF.mk (inputUnits _ x).toArray

theorem fixedFormula_sat (m : Table q 2) (n f : Nat) (x : Fin n → Bool)
    (s : Fin (wireCount m n f) → Bool) :
    (fixedFormula m n f x).Sat s ↔
      (formula m n f).Sat s ∧ (machineCircuit m n f).Agrees x s := by
  rw [fixedFormula, CNF.sat_append, inputUnits_sat, agrees_prefix]

theorem fixedFormula_accepts (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (∃ s, (fixedFormula m n f x).Sat s) ↔ Accepts m n f x :=
  (exists_congr fun s => fixedFormula_sat m n f x s).trans (fixedInput m n f x)

theorem fixedFormula_unique (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (∃! s, (fixedFormula m n f x).Sat s) ↔ Accepts m n f x := by
  simp only [fixedFormula_sat, fixedInput_unique]

theorem inputUnits_counts (extra : Nat) (x : Fin n → Bool) :
    (inputUnits extra x).length = n ∧
      ((inputUnits extra x).map CNF.Clause.size).sum = n := by
  simp [inputUnits, List.map_map, Function.comp_def, unitClause]

theorem appended_counts (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (fixedFormula m n f x).clauses.size = (formula m n f).clauses.size + n ∧
      ((fixedFormula m n f x).clauses.toList.map CNF.Clause.size).sum =
        ((formula m n f).clauses.toList.map CNF.Clause.size).sum + n := by
  obtain ⟨hc, hl⟩ := inputUnits_counts
    (gates (WritableTransport.machine m f) n (2 * n + f + 3)).length x
  change ((formula m n f).clauses ++ (inputUnits _ x).toArray).size = _ ∧
    (((formula m n f).clauses ++ (inputUnits _ x).toArray).toList.map CNF.Clause.size).sum = _
  simp only [Array.size_append, List.size_toArray, hc, Array.toList_append,
    List.map_append, List.sum_append, hl, and_self]

theorem fixedFormula_bounds (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (fixedFormula m n f x).clauses.size ≤ 3 * wirePolynomial q n f + 1 + n ∧
      ((fixedFormula m n f x).clauses.toList.map CNF.Clause.size).sum ≤
        7 * wirePolynomial q n f + 1 + n := by
  obtain ⟨_, hc, hl⟩ := representation_bounds m n f
  obtain ⟨ec, el⟩ := appended_counts m n f x
  rw [ec, el]
  exact ⟨Nat.add_le_add_right hc n, Nat.add_le_add_right hl n⟩

theorem empty_input (m : Table q 2) (f : Nat) (x : Fin 0 → Bool) :
    fixedFormula m 0 f x = formula m 0 f := by
  change (formula m 0 f).append ⟨#[]⟩ = formula m 0 f
  cases formula m 0 f
  simp [CNF.append]

private def HasSat (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : Prop :=
  ∃ s, (fixedFormula m n f x).Sat s

private theorem hasSat_iff_classify (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    HasSat m n f x ↔
      classify m f (initial (WritableTransport.encode (List.ofFn x))) = .accepted :=
  (fixedFormula_accepts m n f x).trans (accepts_iff_classify m n f x)

theorem fixed_controls :
    HasSat WritableTransport.revisit 1 7 (fun _ => true) ∧
    ¬ HasSat WritableTransport.revisit 1 7 (fun _ => false) ∧
    ¬ HasSat WritableTransport.revisit 1 6 (fun _ => true) ∧
    HasSat (#v[.accept] : Table 0 2) 0 0 Fin.elim0 := by
  have yes : List.ofFn (fun _ : Fin 1 => true) = [true] := by decide
  have no : List.ofFn (fun _ : Fin 1 => false) = [false] := by decide
  have blank : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
  have rejected : classify WritableTransport.revisit 7
      (initial (WritableTransport.encode [false])) = .rejected := rfl
  simp only [hasSat_iff_classify, yes, no, blank, WritableTransport.local_controls, rejected]
  decide

#print axioms transport_input_iff
#print axioms transport_agrees_prefix
#print axioms agrees_prefix
#print axioms inputUnits
#print axioms inputUnits_sat
#print axioms fixedFormula
#print axioms fixedFormula_sat
#print axioms fixedFormula_accepts
#print axioms fixedFormula_unique
#print axioms inputUnits_counts
#print axioms appended_counts
#print axioms fixedFormula_bounds
#print axioms empty_input
#print axioms fixed_controls

end FixedTableauCNF
