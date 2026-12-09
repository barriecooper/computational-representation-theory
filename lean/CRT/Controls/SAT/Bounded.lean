module

public import CRT.SAT.Bounded.Core
public import CRT.Examples.Boolean.Circuits
public import Std.Sat.CNF.Unit
meta import CRT.SAT.Bounded.Core
meta import CRT.Examples.Boolean.Circuits
meta import Std.Sat.CNF.Basic

@[expose] public section

namespace Incidence.BoundedSAT.Examples

open Std.Sat

def different (a b : Fin n) : List (CNF.Clause (Fin n)) :=
  [(CNF.Clause.unit a true).add b true, (CNF.Clause.unit a false).add b false]

/-- The root and left child overlap on two bits. The odd cycle is inconsistent. -/
def parityCycle (odd : Bool) : Tree 4 :=
  .fork [0, 1, 2] (different 0 1 ++ if odd then different 2 0 else [])
    (.leaf [1, 2] (different 1 2)) (.leaf [] [])

theorem holds_different (x : Assignment n) (a b : Fin n) :
    Tree.Holds (different a b) x ↔ x a ≠ x b := by
  simp only [Tree.Holds, different, List.mem_cons, List.mem_nil_iff, or_false,
    or_imp, forall_and, forall_eq, CNF.Clause.eval_add, CNF.Clause.eval_unit]
  cases x a <;> cases x b <;> simp

theorem odd_cycle_unsat : ¬ ∃ x, (parityCycle true).formula.Sat x := by
  rintro ⟨x, hx⟩
  have hall : Tree.Holds (parityCycle true).clauses x := by
    intro c hc
    have ha : c ∈ (parityCycle true).formula.clauses := ((parityCycle true).covers_formula c).mp hc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
    exact (Array.all_eq_true.mp hx) i hi
  have different_of_subset (a b : Fin 4)
      (h : different a b ⊆ (parityCycle true).clauses) : x a ≠ x b :=
    (holds_different x a b).mp (fun c hc => hall c (h hc))
  have hab := different_of_subset 0 1 (fun c hc => by simp [parityCycle, Tree.clauses, hc])
  have hbc := different_of_subset 1 2 (fun c hc => by simp [parityCycle, Tree.clauses, hc])
  have hca := different_of_subset 2 0 (fun c hc => by simp [parityCycle, Tree.clauses, hc])
  cases ha : x 0 <;> cases hb : x 1 <;> cases hc : x 2 <;> simp_all

#guard (parityCycle false).validCheck && (parityCycle true).validCheck &&
  (parityCycle false).decideSAT && !(parityCycle true).decideSAT

#guard (Tree.leaf ([] : Bag 0) []).decideSAT &&
  !(Tree.leaf ([] : Bag 0) [CNF.Clause.empty]).decideSAT

def tseitinTree (c : BooleanCircuit.Circuit m n) : Tree n :=
  .leaf (List.finRange n) c.emitted

theorem tseitinTree_valid (c : BooleanCircuit.Circuit m n) : (tseitinTree c).Valid := by
  exact ⟨List.nodup_finRange _, fun _ _ v _ => List.mem_finRange v⟩

theorem tseitinTree_correct (c : BooleanCircuit.Circuit m n) :
    (tseitinTree c).decideSAT = true ↔ ∃ x, c.outputValue x = true := by
  rw [Tree.decideSAT_correct _ (tseitinTree_valid c) c.cnf (by
    intro clause
    simp [Tree.clauses, tseitinTree, BooleanCircuit.Circuit.cnf])]
  exact c.equisatisfiable

#guard (tseitinTree (BooleanCircuit.Examples.sharing false)).decideSAT &&
  !(tseitinTree BooleanCircuit.Examples.contradiction).decideSAT

end Incidence.BoundedSAT.Examples
