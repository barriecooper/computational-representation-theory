module

public import CRT.Machines.NativePost.Run
public import CRT.Boolean.Circuits.Tseitin

@[expose] public section

namespace NativePost

open Incidence.BoundedTM0 Incidence.BooleanCircuit Std.Sat

/-- Fix the circuit input rows to the requested word.
This uses the same input-agreement predicate as the local Tseitin theorem. -/
def inputUnits (C : Circuit n v) (x : Fin n → Bool) : List (CNF.Clause (Fin v)) :=
  (List.finRange v).filterMap fun j =>
    match C.row j with
    | .input i => some (unitClause j (x i))
    | _ => none

theorem inputUnits_sat (C : Circuit n v) (x : Fin n → Bool) (s : Fin v → Bool) :
    (CNF.mk (inputUnits C x).toArray).Sat s ↔ C.Agrees x s := by
  simp only [CNF.Sat, CNF.eval, inputUnits, List.all_toArray, List.all_eq_true,
    List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · intro h v i hi
    have he := h (unitClause v (x i)) ⟨v, by simp [hi]⟩
    simpa [unitClause, CNF.Clause.eval_add, CNF.Clause.eval_empty] using he
  · rintro h c ⟨j, hj⟩
    cases hr : C.row j <;> simp [hr] at hj
    subst c
    rename_i i
    simp [unitClause, CNF.Clause.eval_add, CNF.Clause.eval_empty, h j i hr]

def fixed (C : Circuit n v) (x : Fin n → Bool) : CNF (Fin v) :=
  C.cnf ++ CNF.mk (inputUnits C x).toArray

theorem fixed_clauses (C : Circuit n v) (x : Fin n → Bool) :
    (fixed C x).clauses = C.emitted.toArray ++ (inputUnits C x).toArray := by
  rw [fixed, CNF.Internal.clauses_append]
  rfl

theorem fixed_sat (C : Circuit n v) (x : Fin n → Bool) (s : Fin v → Bool) :
    (fixed C x).Sat s ↔ C.cnf.Sat s ∧ C.Agrees x s := by
  rw [fixed, CNF.sat_append, inputUnits_sat]

def generate (m : Table q 2) (n f : Nat) (x : Fin n → Bool) :=
  fixed (acceptanceCircuit m n f) x

theorem generate_correct (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    (∃ a, (generate m n f x).Sat a) ↔
      ∃ t events, Legal m (initial (word x)) events t ∧ events.length ≤ f ∧ status m t = .accepted := by
  simp only [generate, fixed_sat, Circuit.fixedInput_exists, output_accepts]

theorem generate_unique (m : Table q 2) (x : Fin n → Bool) (f : Nat) :
    (∃! a, (generate m n f x).Sat a) ↔
      ∃ t events, Legal m (initial (word x)) events t ∧ events.length ≤ f ∧ status m t = .accepted := by
  simp only [generate, fixed_sat, Circuit.fixedInput_unique, output_accepts]

#print axioms generate
#print axioms generate_correct
#print axioms generate_unique

end NativePost
