import NumberingTransport
import CNFHeader

namespace ConcreteTableauSAT

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Incidence.BoundedTM0 Std.Sat
open IndexedTableau NumberedCircuit NumberingTransport

private abbrev horizon (n f : Nat) : Nat := 2 * n + f + 3

theorem machine_output (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    evalOutput (List.ofFn x) (machineGates m n f order)
      (outputIndex 1 (WritableTransport.Control q f) n (horizon n f)) = true ↔
      TableauCNF.Accepts m n f x := by
  have h := output_agreement order (frontierNumbering 1 (WritableTransport.Control q f))
    (initBit (WritableTransport.machine m f)) (recordAction m f) (List.ofFn x) (horizon n f)
  rw [List.length_ofFn] at h
  change evalOutput (List.ofFn x) (machineGates m n f order) _ =
    evalOutput (List.ofFn x) (machineGates m n f (frontierNumbering 1 (WritableTransport.Control q f))) _ at h
  rw [h, machineGates_frontier, outputIndex_frontier]
  have ha := CircuitTransport.machine_accepts_iff_legal m n f x
  unfold CircuitTransport.machineCircuit at ha
  rw [CircuitTransport.output_eq] at ha
  exact ha

private abbrev numberedOutput (q n f : Nat) : Nat :=
  outputIndex 1 (WritableTransport.Control q f) n (horizon n f)

def numberedCircuit (m : Table q 2) (n f : Nat) (order : Numbering 1 (WritableTransport.Control q f)) :
    Incidence.BooleanCircuit.Circuit n (n + (machineGates m n f order).length) :=
  CircuitTransport.transport (machineGates_valid m n f order) (numberedOutput q n f)
    (orderedGates_output_lt order _ _ n (horizon n f))

def numberedFormula (m : Table q 2) (n f : Nat) (order : Numbering 1 (WritableTransport.Control q f))
    (x : Fin n → Bool) : CNF (Fin (n + (machineGates m n f order).length)) :=
  (numberedCircuit m n f order).cnf ++ CNF.mk (FixedTableauCNF.inputUnits _ x).toArray

theorem numberedFormula_sat (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool)
    (s : Fin (n + (machineGates m n f order).length) → Bool) :
    (numberedFormula m n f order x).Sat s ↔
      (numberedCircuit m n f order).cnf.Sat s ∧ (numberedCircuit m n f order).Agrees x s := by
  rw [numberedFormula, CNF.sat_append, FixedTableauCNF.inputUnits_sat]
  exact and_congr_right fun _ => (FixedTableauCNF.transport_agrees_prefix _ _ _ x s).symm

theorem numberedCircuit_accepts (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    (numberedCircuit m n f order).outputValue x = true ↔ TableauCNF.Accepts m n f x := by
  have hw : numberedOutput q n f < n + (machineGates m n f order).length :=
    orderedGates_output_lt order _ _ n (horizon n f)
  have h : (numberedCircuit m n f order).outputValue x =
      evalOutput (List.ofFn x) (machineGates m n f order) (numberedOutput q n f) :=
    CircuitTransport.output_eq (machineGates_valid m n f order) _ hw x
  rw [h]
  exact machine_output m n f order x

theorem numberedFormula_accepts (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    (∃ s, (numberedFormula m n f order x).Sat s) ↔ TableauCNF.Accepts m n f x :=
  (exists_congr fun s => numberedFormula_sat m n f order x s).trans
    (((numberedCircuit m n f order).fixedInput_exists x).trans (numberedCircuit_accepts m n f order x))

theorem numberedFormula_unique (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    (∃! s, (numberedFormula m n f order x).Sat s) ↔ TableauCNF.Accepts m n f x := by
  simp only [numberedFormula_sat]
  exact ((numberedCircuit m n f order).fixedInput_unique x).trans
    (numberedCircuit_accepts m n f order x)

theorem machineBits_exact (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    machineBits m n f order x = some (ExecutableCNF.writeBits (numberedFormula m n f order x)) :=
  congrArg (Option.map ExecutableCNF.writeBits)
    (ExecutableCNF.fromCode_valid _ _ x (machineGates_valid m n f order)
      (orderedGates_output_lt order _ _ n (horizon n f)))

/-- The actual executable generator uses the concrete mixed-radix order with no numbering input. -/
def generate (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : List Bool :=
  ExecutableCNF.writeBits (numberedFormula m n f (concreteNumbering q f) x)

theorem generate_correct (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    CNFHeader.Satisfiable (generate m n f x) ↔ TableauCNF.Accepts m n f x :=
  (CNFHeader.satisfiable_write _
    (ExecutableCNF.circuit_input_widths (numberedCircuit m n f (concreteNumbering q f)) x)).trans
    (numberedFormula_accepts m n f (concreteNumbering q f) x)

theorem generate_matches_checked_encoder (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    machineBits m n f (concreteNumbering q f) x = some (generate m n f x) :=
  machineBits_exact m n f (concreteNumbering q f) x

theorem numbered_variable_count (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) :
    Fintype.card (Fin (n + (machineGates m n f order).length)) = TableauCNF.wirePolynomial q n f :=
  (Fintype.card_fin _).trans ((Nat.add_comm _ _).trans (machineGates_length m n f order))

theorem numbered_counts (m : Table q 2) (n f : Nat)
    (order : Numbering 1 (WritableTransport.Control q f)) (x : Fin n → Bool) :
    (numberedFormula m n f order x).clauses.size ≤ 3 * TableauCNF.wirePolynomial q n f + 1 + n ∧
      ((numberedFormula m n f order x).clauses.toList.map CNF.Clause.size).sum ≤
        7 * TableauCNF.wirePolynomial q n f + 1 + n := by
  let C := numberedCircuit m n f order
  let G := (machineGates m n f order).length
  have hv : n + G = TableauCNF.wirePolynomial q n f := by
    rw [Nat.add_comm]
    exact machineGates_length m n f order
  obtain ⟨hc, hl⟩ := C.emitted_bounds
  obtain ⟨ec, el⟩ := FixedTableauCNF.inputUnits_counts G x
  change ((C.emitted.toArray ++ (FixedTableauCNF.inputUnits G x).toArray).size ≤ _) ∧
    (((C.emitted.toArray ++ (FixedTableauCNF.inputUnits G x).toArray).toList.map CNF.Clause.size).sum ≤ _)
  simp only [Array.size_append, List.size_toArray, ec, Array.toList_append,
    List.map_append, List.sum_append, el]
  rw [← hv]
  exact ⟨Nat.add_le_add_right hc _, Nat.add_le_add_right hl _⟩

theorem generate_bit_bound (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    let P := TableauCNF.wirePolynomial q n f
    (generate m n f x).length ≤
      2 * (P + 1) + 1 + 2 * (3 * P + 2 + n) + (7 * P + 1 + n) * (1 + P) := by
  dsimp only
  let G := (machineGates m n f (concreteNumbering q f)).length
  have hv : n + G = TableauCNF.wirePolynomial q n f :=
    (Nat.add_comm n G).trans (machineGates_length m n f _)
  obtain ⟨hc, hl⟩ := numbered_counts m n f (concreteNumbering q f) x
  unfold generate
  rw [ExecutableCNF.writeBits_length]
  have hw : ExecutableCNF.indexWidth (n + G) ≤ TableauCNF.wirePolynomial q n f := by
    rw [hv]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : (n + G + 1).log2 ≤ TableauCNF.wirePolynomial q n f + 1 :=
    (Nat.log2_le_self _).trans (Nat.le_of_eq (congrArg (· + 1) hv))
  have hp := Nat.mul_le_mul hl (Nat.add_le_add_left hw 1)
  dsimp only [G] at hv hh hp
  omega

/-- Abstract one-unit charges for each enumerated action, gate and operand, each
emitted clause and literal, and each output bit. The tariff counts materialized records and symbols. -/
def representationCharge (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : Nat :=
  let order := concreteNumbering q f
  let gs := machineGates m n f order
  let cnf := numberedFormula m n f order x
  (ControlTable.transitionTable m f).toList.length + gs.length + (gs.map fun e => e.2.length).sum +
    cnf.clauses.size + (cnf.clauses.toList.map CNF.Clause.size).sum + (generate m n f x).length

theorem representationCharge_bound (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    let P := TableauCNF.wirePolynomial q n f
    let S := ControlTable.controlCount q f
    representationCharge m n f x ≤
      9 * S + 3 * (P - n) + (3 * P + 1 + n) + (7 * P + 1 + n) +
        (2 * (P + 1) + 1 + 2 * (3 * P + 2 + n) + (7 * P + 1 + n) * (1 + P)) := by
  dsimp only [representationCharge]
  have hg := machineGates_length m n f (concreteNumbering q f)
  have ho := numbered_operand_count m n f (concreteNumbering q f)
  dsimp only at ho
  obtain ⟨hc, hl⟩ := numbered_counts m n f (concreteNumbering q f) x
  have hb := generate_bit_bound m n f x
  dsimp only at hb
  rw [ControlTable.transitionTable_length]
  omega

theorem generate_size_family (m : Table q 2) (fuel : Nat → Nat)
    (hf : Cslib.PolynomiallyBounded fuel) (input : (n : Nat) → Fin n → Bool) :
    Cslib.PolynomiallyBounded fun n => (generate m n (fuel n) (input n)).length := by
  apply Cslib.PolynomiallyBounded.mono_of_le
    (g := fun n =>
      let P := TableauCNF.wirePolynomial q n (fuel n)
      2 * (P + 1) + 1 + 2 * (3 * P + 2 + n) + (7 * P + 1 + n) * (1 + P))
  · dsimp [TableauCNF.wirePolynomial]
    fun_prop
  · exact fun n => generate_bit_bound m n (fuel n) (input n)

private theorem generate_classifies (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    CNFHeader.Satisfiable (generate m n f x) ↔
      classify m f (initial (WritableTransport.encode (List.ofFn x))) = .accepted :=
  (generate_correct m n f x).trans (TableauCNF.accepts_iff_classify m n f x)

theorem generate_controls :
    CNFHeader.Satisfiable (generate WritableTransport.revisit 1 7 (fun _ => true)) ∧
    ¬ CNFHeader.Satisfiable (generate WritableTransport.revisit 1 7 (fun _ => false)) ∧
    ¬ CNFHeader.Satisfiable (generate WritableTransport.revisit 1 6 (fun _ => true)) ∧
    CNFHeader.Satisfiable (generate (#v[.accept] : Table 0 2) 0 0 Fin.elim0) ∧
    ¬ CNFHeader.Satisfiable (generate (#v[.reject] : Table 0 2) 0 0 Fin.elim0) := by
  have yes : List.ofFn (fun _ : Fin 1 => true) = [true] := by decide
  have no : List.ofFn (fun _ : Fin 1 => false) = [false] := by decide
  have blank : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
  have rejected : classify WritableTransport.revisit 7
      (initial (WritableTransport.encode [false])) = .rejected := rfl
  simp only [generate_classifies, yes, no, blank, WritableTransport.local_controls, rejected]
  decide

#print axioms machine_output
#print axioms numberedFormula_sat
#print axioms numberedFormula_accepts
#print axioms numberedFormula_unique
#print axioms machineBits_exact
#print axioms generate
#print axioms generate_correct
#print axioms generate_matches_checked_encoder
#print axioms numbered_variable_count
#print axioms numbered_counts
#print axioms generate_bit_bound
#print axioms representationCharge_bound
#print axioms generate_size_family
#print axioms generate_controls

end ConcreteTableauSAT
