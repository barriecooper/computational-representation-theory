module

public import CRT.Foundations.DAG.Syntax
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators

namespace Incidence.OperandDAG.Examples

/-- Reverse indexing puts the output at zero and the input at the last index.
Each gate is multiplication with both operands at the next vertex. -/
def repeatedSquaring (n : Nat) : OperandDAG (Fin (n + 1)) Unit Unit Unit where
  rankBound := n + 1
  rank v := ⟨n - v.val, by omega⟩
  node v := if v.val < n then .gate () 2 else .input ()
  operand v i := ⟨v.val + 1, by
    by_contra h
    have hv : ¬ v.val < n := by omega
    simpa [hv, OperandNode.arity] using i.isLt⟩
  operand_lt v i := by
    change n - (v.val + 1) < n - v.val
    by_cases hv : v.val < n
    · omega
    · have := i.isLt
      simp [hv, OperandNode.arity] at this
  outputCount := 1
  output _ := 0

private def squaringGates (n : Nat) : Fin n ≃ (repeatedSquaring n).Gate where
  toFun j := ⟨j.castSucc, by simp [repeatedSquaring, j.isLt, OperandNode.isGate]⟩
  invFun g := ⟨g.val.val, by
    have h := g.property
    by_contra hn
    simp [repeatedSquaring, hn, OperandNode.isGate] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem repeatedSquaring_stored (n : Nat) :
    (repeatedSquaring n).storedGateCount = n := by
  rw [storedGateCount, Nat.card_congr (squaringGates n).symm, Nat.card_fin]

private theorem squaring_output (n : Nat) (v : Fin (n + 1)) :
    Nat.card ((repeatedSquaring n).OutputAt v) = if v.val = 0 then 1 else 0 := by
  split
  · rename_i hv
    have h : (0 : Fin (n + 1)) = v := Fin.ext hv.symm
    have e : (repeatedSquaring n).OutputAt v ≃ Fin 1 := Equiv.subtypeUnivEquiv fun _ => h
    rw [Nat.card_congr e, Nat.card_fin]
  · rename_i hv
    have : IsEmpty ((repeatedSquaring n).OutputAt v) :=
      ⟨fun j => hv (congrArg Fin.val j.property).symm⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem squaring_ports (n : Nat) (w v : Fin (n + 1)) :
    Nat.card ((repeatedSquaring n).PortAt w v) = if w.val + 1 = v.val then 2 else 0 := by
  split
  · rename_i h
    have hw : w.val < n := by omega
    have e : (repeatedSquaring n).PortAt w v ≃ (repeatedSquaring n).Port w :=
      Equiv.subtypeUnivEquiv fun _ => Fin.ext h
    rw [Nat.card_congr e, Nat.card_fin]
    simp [repeatedSquaring, hw, OperandNode.arity]
  · rename_i h
    have : IsEmpty ((repeatedSquaring n).PortAt w v) :=
      ⟨fun i => h (congrArg Fin.val i.property)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem repeatedSquaring_multiplicity (n : Nat) (v : Fin (n + 1)) :
    (repeatedSquaring n).multiplicity v = 2 ^ v.val := by
  rw [multiplicity_recurrence, squaring_output]
  simp only [squaring_ports]
  by_cases hv : v.val = 0
  · rw [ite_eq_left hv, hv, pow_zero]
    simp
  · rw [ite_eq_right hv, zero_add]
    let w : Fin (n + 1) := ⟨v.val - 1, by omega⟩
    rw [Finset.sum_eq_single w]
    · have h : w.val + 1 = v.val := by dsimp [w]; omega
      rw [ite_eq_left h, repeatedSquaring_multiplicity, ← h, pow_succ, Nat.mul_comm]
    · intro j _ hj
      have h : j.val + 1 ≠ v.val := by
        intro eq
        apply hj
        apply Fin.ext
        dsimp [w]
        omega
      simp [h]
    · simp
termination_by v.val
decreasing_by omega

private theorem sum_powers_two (n : Nat) :
    (∑ j : Fin n, (2 : Nat) ^ j.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    have positive : 0 < (2 : Nat) ^ n := Nat.two_pow_pos _
    omega

theorem repeatedSquaring_unfolded (n : Nat) :
    (repeatedSquaring n).unfoldedGateCount = 2 ^ n - 1 := by
  rw [unfoldedGateCount_eq]
  calc
    _ = ∑ j : Fin n, (2 : Nat) ^ j.val := by
      apply (Fintype.sum_equiv (squaringGates n) _ _ ?_).symm
      intro j
      exact (repeatedSquaring_multiplicity n j.castSucc).symm
    _ = _ := sum_powers_two n

/-- Outputs select gate 2 twice and gate 1 once. Gates 1 and 2 each
use their predecessor twice. Gate 3 also consumes gate 1 but is unused,
and vertex 4 is an unused scalar. -/
def sharedExample : OperandDAG (Fin 5) Unit Unit Unit where
  rankBound := 5
  rank v := v
  node v := match v.val with
    | 0 => .input ()
    | 1 | 2 => .gate () 2
    | 3 => .gate () 1
    | _ => .scalar ()
  operand v _ := ⟨if v.val = 3 then 1 else v.val - 1, by
    have bound := v.isLt
    split <;> omega⟩
  operand_lt v i := by
    have hv : v.val ≠ 0 := by
      intro h
      have hi := i.isLt
      simp [h, OperandNode.arity] at hi
    change (if v.val = 3 then 1 else v.val - 1) < v.val
    split <;> omega
  outputCount := 3
  output i := if i.val = 1 then 1 else 2

private theorem card_fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (v : β) :
    Nat.card {i // f i = v} = (Finset.univ.filter fun i => f i = v).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem shared_multiplicity (v : Fin 5) :
    sharedExample.multiplicity v =
      if v = 0 then 10 else if v = 1 then 5 else if v = 2 then 2 else 0 := by
  have recurrence (j : Fin 5) := sharedExample.multiplicity_recurrence j
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, OutputAt,
    PortAt, card_fiber] at recurrence
  have h0 := recurrence 0
  have h1 := recurrence 1
  have h2 := recurrence 2
  have h3 := recurrence 3
  have h4 := recurrence 4
  change _ = 0 + (0 * _ + (2 * _ + (0 * _ + (0 * _ + 0 * _)))) at h0
  change _ = 1 + (0 * _ + (0 * _ + (2 * _ + (1 * _ + 0 * _)))) at h1
  change _ = 2 + (0 * _ + (0 * _ + (0 * _ + (0 * _ + 0 * _)))) at h2
  change _ = 0 + (0 * _ + (0 * _ + (0 * _ + (0 * _ + 0 * _)))) at h3
  change _ = 0 + (0 * _ + (0 * _ + (0 * _ + (0 * _ + 0 * _)))) at h4
  simp only [zero_mul, one_mul, add_zero, zero_add] at h0 h1 h2 h3 h4
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
    have bound := v.isLt
    have cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 := by omega
    rcases cases with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4]

theorem sharedExample_counts :
    sharedExample.multiplicity 0 = 10 ∧ sharedExample.multiplicity 1 = 5 ∧
      sharedExample.multiplicity 2 = 2 ∧ ¬ sharedExample.Reachable 3 ∧
      ¬ sharedExample.Reachable 4 := by
  rw [← multiplicity_eq_zero_iff, ← multiplicity_eq_zero_iff]
  simp [shared_multiplicity]

/-- A gate with no operands is still counted. Two output occurrences can
each select it, even when there are no leaves. -/
def nullaryExample : OperandDAG (Fin 1) Unit Unit Unit where
  rankBound := 1
  rank v := v
  node _ := .gate () 0
  operand _ i := Fin.elim0 i
  operand_lt _ i := Fin.elim0 i
  outputCount := 2
  output _ := 0

theorem nullaryExample_multiplicity :
    nullaryExample.multiplicity 0 = 2 := by
  have outputs : nullaryExample.OutputAt 0 ≃ Fin 2 :=
    Equiv.subtypeUnivEquiv fun _ => rfl
  have noPorts (w : Fin 1) : Nat.card (nullaryExample.PortAt w 0) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun i => Fin.elim0 i.val⟩)
  rw [multiplicity_recurrence, Nat.card_congr outputs, Nat.card_fin]
  simp only [noPorts, zero_mul, Finset.sum_const_zero, add_zero]

end Incidence.OperandDAG.Examples
