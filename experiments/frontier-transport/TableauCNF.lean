import CircuitTransport

namespace TableauCNF

open Incidence.BoundedTM0 Std.Sat
open Cslib.Circuits.Boolean.Tableau
open CircuitTransport

/-- The finite variable range includes every stored row of the transported tableau. -/
noncomputable abbrev wireCount (m : Table q 2) (n f : Nat) : Nat :=
  n + (gates (WritableTransport.machine m f) n (2 * n + f + 3)).length

noncomputable def formula (m : Table q 2) (n f : Nat) : CNF (Fin (wireCount m n f)) :=
  (machineCircuit m n f).cnf

def Accepts (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : Prop :=
  ∃ t events, Legal m (initial (WritableTransport.encode (List.ofFn x))) events t ∧
    events.length ≤ f ∧ status m t = .accepted

theorem accepts_iff_classify (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    Accepts m n f x ↔
      classify m f (initial (WritableTransport.encode (List.ofFn x))) = .accepted :=
  (accepts_iff m f (initial (WritableTransport.encode (List.ofFn x)))).symm

/-- Agreement is an external predicate on assignments. -/
theorem fixedInput (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (∃ s, (formula m n f).Sat s ∧ (machineCircuit m n f).Agrees x s) ↔ Accepts m n f x :=
  ((machineCircuit m n f).fixedInput_exists x).trans (machine_accepts_iff_legal m n f x)

theorem fixedInput_unique (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    (∃! s : Fin (wireCount m n f) → Bool,
      (formula m n f).Sat s ∧ (machineCircuit m n f).Agrees x s) ↔ Accepts m n f x :=
  ((machineCircuit m n f).fixedInput_unique x).trans (machine_accepts_iff_legal m n f x)

theorem existentialInput (m : Table q 2) (n f : Nat) :
    (∃ s, (formula m n f).Sat s) ↔ ∃ x, Accepts m n f x :=
  (machineCircuit m n f).equisatisfiable.trans
    (exists_congr fun x => machine_accepts_iff_legal m n f x)

/-- Closed polynomial for the declared wire range, using numeric fuel. -/
def wirePolynomial (q n f : Nat) : Nat :=
  let T := 2 * n + f + 3
  let S := (q + 1) * (f + 1) + 2
  n + (2 + (T + 1) *
    (94 * (2 * T + 1) + (18 * S + (S + 14) * (9 * S + 1)) + 16 * (S + 5)))

theorem wireCount_eq (m : Table q 2) (n f : Nat) :
    wireCount m n f = wirePolynomial q n f := by
  unfold wireCount wirePolynomial
  rw [machine_stored_gates_exact]

theorem representation_bounds (m : Table q 2) (n f : Nat) :
    Fintype.card (Fin (wireCount m n f)) = wirePolynomial q n f ∧
      (formula m n f).clauses.size ≤ 3 * wirePolynomial q n f + 1 ∧
      ((machineCircuit m n f).emitted.map CNF.Clause.size).sum ≤
        7 * wirePolynomial q n f + 1 := by
  have bounds := (machineCircuit m n f).emitted_bounds
  change (machineCircuit m n f).emitted.length ≤ 3 * wireCount m n f + 1 ∧
    ((machineCircuit m n f).emitted.map CNF.Clause.size).sum ≤ 7 * wireCount m n f + 1 at bounds
  rw [wireCount_eq] at bounds
  exact ⟨(Fintype.card_fin _).trans (wireCount_eq m n f), by
    simpa only [formula, Incidence.BooleanCircuit.Circuit.cnf, List.size_toArray] using bounds⟩

/-- Length arithmetic for the specified framing, with the wire-index width supplied.
This expression is not an implementation of a serializer. -/
theorem encodedLength_bound (m : Table q 2) (n f w : Nat) :
    let P := wirePolynomial q n f
    let header := 2 * Nat.log2 (P + 1) + 1
    let clauses := (formula m n f).clauses.size
    let literals := ((machineCircuit m n f).emitted.map CNF.Clause.size).sum
    header + 2 * (clauses + 1) + literals * (1 + w) ≤
      header + 2 * (3 * P + 2) + (7 * P + 1) * (1 + w) := by
  dsimp only
  obtain ⟨_, hc, hl⟩ := representation_bounds m n f
  have h := Nat.mul_le_mul_right (1 + w) hl
  omega

private def FixedSat (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : Prop :=
  ∃ s, (formula m n f).Sat s ∧ (machineCircuit m n f).Agrees x s

private def HasSat (m : Table q 2) (n f : Nat) : Prop :=
  ∃ s, (formula m n f).Sat s

private theorem fixedSat_iff_classify (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :
    FixedSat m n f x ↔
      classify m f (initial (WritableTransport.encode (List.ofFn x))) = .accepted :=
  (fixedInput m n f x).trans (accepts_iff_classify m n f x)

private theorem hasSat_of_fixedSat (m : Table q 2) (n f : Nat) (x : Fin n → Bool)
    (h : FixedSat m n f x) : HasSat m n f :=
  (existentialInput m n f).mpr ⟨x, (fixedInput m n f x).mp h⟩

theorem input_controls :
    FixedSat WritableTransport.revisit 1 7 (fun _ => true) ∧
    HasSat WritableTransport.revisit 1 7 ∧
    ¬ FixedSat WritableTransport.revisit 1 7 (fun _ => false) ∧
    ¬ FixedSat WritableTransport.revisit 1 6 (fun _ => true) ∧
    FixedSat (#v[.accept] : Table 0 2) 0 0 Fin.elim0 := by
  have yes : List.ofFn (fun _ : Fin 1 => true) = [true] := by decide
  have no : List.ofFn (fun _ : Fin 1 => false) = [false] := by decide
  have empty : List.ofFn (Fin.elim0 : Fin 0 → Bool) = [] := rfl
  have accepted := (fixedSat_iff_classify WritableTransport.revisit 1 7 (fun _ => true)).mpr
    (by rw [yes]; exact WritableTransport.local_controls.1)
  refine ⟨accepted, hasSat_of_fixedSat WritableTransport.revisit 1 7 (fun _ => true) accepted,
    ?_, ?_, ?_⟩
  · rw [fixedSat_iff_classify, no]
    have hFalse : classify WritableTransport.revisit 7
        (initial (WritableTransport.encode [false])) = .rejected := rfl
    rw [hFalse]
    decide
  · rw [fixedSat_iff_classify, yes, WritableTransport.local_controls.2.1]
    decide
  · rw [fixedSat_iff_classify, empty]
    exact WritableTransport.local_controls.2.2.2.2.2.1

#print axioms wireCount
#print axioms formula
#print axioms Accepts
#print axioms accepts_iff_classify
#print axioms fixedInput
#print axioms fixedInput_unique
#print axioms existentialInput
#print axioms wirePolynomial
#print axioms wireCount_eq
#print axioms representation_bounds
#print axioms encodedLength_bound
#print axioms FixedSat
#print axioms HasSat
#print axioms fixedSat_iff_classify
#print axioms hasSat_of_fixedSat
#print axioms input_controls
#print axioms Incidence.BooleanCircuit.Circuit.fixedInput_exists
#print axioms Incidence.BooleanCircuit.Circuit.fixedInput_unique
#print axioms Incidence.BooleanCircuit.Circuit.equisatisfiable
#print axioms Incidence.BooleanCircuit.Circuit.emitted_bounds

end TableauCNF
