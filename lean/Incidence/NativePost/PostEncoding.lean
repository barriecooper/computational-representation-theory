module

public import Incidence.NativePost.PostCNF
public import Incidence.NativePost.PostBits
meta import Incidence.NativePost.PostBits

@[expose] public section

namespace NativePost

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

theorem fixed_widths (C : Circuit n v) (x : Fin n → Bool)
    (c : CNF.Clause (Fin v)) (h : c ∈ (fixed C x).clauses.toList) :
    1 ≤ c.size ∧ c.size ≤ 3 := by
  rw [fixed_clauses] at h
  simp only [Array.toList_append, List.mem_append] at h
  rcases h with h | h
  · simp only [Circuit.emitted, List.mem_cons,
      List.mem_flatMap] at h
    rcases h with h | ⟨j, _, hj⟩
    · subst c
      simp [unitClause]
    · cases hr : C.row j with
      | input i =>
        cases hi : C.inputRep i <;> simp [Circuit.rowClauses, hr, hi] at hj
        rcases hj with h | h <;> subst c <;> simp [unitClause]
      | constant =>
        simp [Circuit.rowClauses, hr, Node.clauses] at hj
        subst c
        simp [unitClause]
      | and | or =>
        simp [Circuit.rowClauses, hr, Node.clauses] at hj
        rcases hj with h | h | h <;> subst c <;> simp [unitClause]
      | not =>
        simp [Circuit.rowClauses, hr, Node.clauses] at hj
        rcases hj with h | h <;> subst c <;> simp [unitClause]
  · simp only [inputUnits, List.mem_filterMap] at h
    obtain ⟨j, _, hj⟩ := h
    cases hr : C.row j <;> simp [hr] at hj
    subst c
    simp [unitClause]

def generateBits (m : Table q 2) (n f : Nat) (x : Fin n → Bool) : List Bool :=
  Bits.write (generate m n f x)

theorem generateBits_correct (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    Bits.Satisfiable (generateBits m n f x) ↔
      ∃ t events, Legal m (initial (word x)) events t ∧ events.length ≤ f ∧ status m t = .accepted :=
  (Bits.satisfiable_write _ (fun c hc => fixed_widths (acceptanceCircuit m n f) x c hc)).trans
    (generate_correct m x f)

-- Invalid width, incomplete header, out-of-range variable, and trailing bits.
#guard (Bits.checkedWrite (CNF.mk #[CNF.Clause.empty] : CNF (Fin 1))).isNone
#guard (Bits.decode [false, false, true, false]).isNone
#guard (Bits.readLiteral 1 [true, true]).isNone
#guard (Bits.decode (Bits.header 1 ++ [false, false, true])).isNone

#print axioms generateBits
#print axioms generateBits_correct

end NativePost
