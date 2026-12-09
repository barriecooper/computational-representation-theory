module

public import CRT.Boolean.Circuits.Tseitin
public import CRT.Boolean.Circuits.Representation
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.BooleanCircuit

namespace Examples

/-- The shared version has a repeated port. The duplicate version computes NOT twice.
Both store an additional unused constant. -/
def sharing (duplicate : Bool) : Circuit 1 5 where
  row v := match v.val with
    | 0 => .and 1 (if duplicate then 2 else 1)
    | 1 => .not 3
    | 2 => if duplicate then .not 3 else .constant true
    | 3 => .input 0
    | _ => .constant false
  output := 0
  rank v := 4 - v.val
  rankBound := 5
  rank_lt _ := by omega
  earlier v u h := by
    cases duplicate <;> fin_cases v <;> fin_cases u <;> simp [Node.operands] at h <;> decide

theorem sharing_cost : (sharing false).gateCount = 2 ∧ (sharing true).gateCount = 3 := by
  decide

theorem sharing_observation (x : Fin 1 → Bool) :
    (sharing false).outputValue x = !x 0 ∧ (sharing true).outputValue x = !x 0 := by
  change ((!x 0 && !x 0) = !x 0) ∧ ((!x 0 && !x 0) = !x 0)
  cases x 0 <;> simp

theorem sharing_within :
    (witnessClass 1).Within Set.univ (fun x => !x 0) 2 :=
  ⟨⟨5, sharing false⟩, fun x _ => (sharing_observation x).1, by decide⟩

theorem sharing_restriction (b : Bool) :
    ((sharing false).evaluationSection.restrict (fun _ : Unit => fun _ : Fin 1 => b)).observe () =
      !b := by
  exact (sharing_observation (fun _ => b)).1

theorem sharing_satisfiable : ∃ s, (sharing false).cnf.Sat s :=
  (sharing false).equisatisfiable.mpr ⟨fun _ => false, (sharing_observation _).1⟩

def constantLeaf (b : Bool) : Circuit 0 2 where
  row v := if v.val = 0 then .constant b else .not 0
  output := 0
  rank v := v.val
  rankBound := 2
  rank_lt v := v.isLt
  earlier v u h := by fin_cases v <;> fin_cases u <;> simp [Node.operands] at h ; decide

theorem constantLeaf_unused_gate :
    (constantLeaf false).schedule.countP (fun r => r.2.isGate) = 1 ∧
      (constantLeaf false).assignment Fin.elim0 1 = true := by
  decide

theorem constantLeaf_false_unsat : ¬ ∃ s, (constantLeaf false).cnf.Sat s := by
  rw [Circuit.equisatisfiable]
  rintro ⟨x, hx⟩
  exact Bool.noConfusion hx

/-- Here two different stored vertices name the same input bit. -/
def contradiction : Circuit 1 4 where
  row v := match v.val with
    | 0 => .and 1 2
    | 1 | 3 => .input 0
    | _ => .not 3
  output := 0
  rank v := 3 - v.val
  rankBound := 4
  rank_lt _ := by omega
  earlier v u h := by fin_cases v <;> fin_cases u <;> simp [Node.operands] at h <;> decide

theorem contradiction_unsat : ¬ ∃ s, contradiction.cnf.Sat s := by
  rw [Circuit.equisatisfiable]
  rintro ⟨x, hx⟩
  have h₀ := contradiction.assignment_equations x (0 : Fin 4)
  have h₁ := contradiction.assignment_equations x (1 : Fin 4)
  have h₂ := contradiction.assignment_equations x (2 : Fin 4)
  have h₃ := contradiction.assignment_equations x (3 : Fin 4)
  change contradiction.assignment x 0 = true at hx
  change contradiction.assignment x 0 =
    (contradiction.assignment x 1 && contradiction.assignment x 2) at h₀
  change contradiction.assignment x 1 = x 0 at h₁
  change contradiction.assignment x 2 = !contradiction.assignment x 3 at h₂
  change contradiction.assignment x 3 = x 0 at h₃
  rw [h₀, h₁, h₂, h₃] at hx
  cases h : x 0 <;> simp [h] at hx

end Examples
end Incidence.BooleanCircuit
