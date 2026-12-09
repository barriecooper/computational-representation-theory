module

public import CRT.Foundations.DAG.Syntax
public import CRT.Representations.Sections.IntrinsicCost
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace Incidence

open Polynomial

inductive PolynomialOp
  | add | sub | mul

def PolynomialOp.apply {R : Type*} [Ring R] (op : PolynomialOp) (a b : R) : R :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

structure PolynomialCircuit (V : Type*) [Fintype V] where
  dag : OperandDAG V Unit ℂ PolynomialOp
  binary : ∀ v op n, dag.node v = .gate op n → n = 2
  singleOutput : dag.outputCount = 1

namespace PolynomialCircuit

variable {V : Type*} [Fintype V] (D : PolynomialCircuit V)

def output : V := D.dag.output ⟨0, by rw [D.singleOutput]; decide⟩

def port (v : V) {op n} (h : D.dag.node v = .gate op n) (i : Fin 2) :
    D.dag.Port v :=
  Fin.cast (by rw [h, OperandNode.arity, D.binary v op n h]) i

noncomputable def polynomialAt (v : V) : ℂ[X] :=
  match h : D.dag.node v with
  | .input _ => X
  | .scalar c => C c
  | .gate op _ => op.apply
    (polynomialAt (D.dag.operand v (D.port v h 0)))
    (polynomialAt (D.dag.operand v (D.port v h 1)))
termination_by (D.dag.rank v).val
decreasing_by all_goals exact D.dag.operand_lt v _

theorem eval_input {v : V} {a : Unit} (h : D.dag.node v = .input a) (x : ℂ) :
    (D.polynomialAt v).eval x = x := by
  rw [polynomialAt]
  split <;> simp_all

theorem eval_scalar {v : V} {c : ℂ} (h : D.dag.node v = .scalar c) (x : ℂ) :
    (D.polynomialAt v).eval x = c := by
  rw [polynomialAt]
  split <;> simp_all

theorem eval_gate {v : V} {op n} (h : D.dag.node v = .gate op n) (x : ℂ) :
    (D.polynomialAt v).eval x =
      op.apply ((D.polynomialAt (D.dag.operand v (D.port v h 0))).eval x)
        ((D.polynomialAt (D.dag.operand v (D.port v h 1))).eval x) := by
  rw [polynomialAt]
  split
  · simp_all
  · simp_all
  · rename_i op' n' he
    obtain ⟨rfl, rfl⟩ := OperandNode.gate.inj (he.symm.trans h)
    cases op' <;> simp [PolynomialOp.apply]

noncomputable def polynomial : ℂ[X] := D.polynomialAt D.output

noncomputable def evaluate (x : ℂ) : ℂ := D.polynomial.eval x

private noncomputable def gatesThrough (v : V) : Finset D.dag.Gate :=
  open Classical in Finset.univ.filter fun g => D.dag.rank g.val ≤ D.dag.rank v

private theorem gatesThrough_lt {v w : V} {op n} (h : D.dag.node v = .gate op n)
    (hr : D.dag.rank w < D.dag.rank v) :
    (D.gatesThrough w).card < (D.gatesThrough v).card := by
  classical
  let g : D.dag.Gate := ⟨v, by simp [h, OperandNode.isGate]⟩
  apply Finset.card_lt_card
  have hs : D.gatesThrough w ⊆ D.gatesThrough v := by
    intro a ha
    simp only [gatesThrough, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.trans hr.le
  refine (Finset.ssubset_iff_of_subset hs).2 ⟨g, ?_, ?_⟩
  · unfold gatesThrough
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, le_rfl⟩
  · intro hg
    exact (not_le.mpr hr) (Finset.mem_filter.mp hg).2

private theorem natDegree_polynomialAt_le (v : V) :
    (D.polynomialAt v).natDegree ≤ 2 ^ (D.gatesThrough v).card := by
  rw [polynomialAt]
  split
  · simp [Nat.one_le_pow]
  · simp
  · rename_i op n h
    let a := D.dag.operand v (D.port v h 0)
    let b := D.dag.operand v (D.port v h 1)
    have ha := natDegree_polynomialAt_le a
    have hb := natDegree_polynomialAt_le b
    have hra := D.gatesThrough_lt h (D.dag.operand_lt v (D.port v h 0))
    have hrb := D.gatesThrough_lt h (D.dag.operand_lt v (D.port v h 1))
    change (D.gatesThrough a).card < (D.gatesThrough v).card at hra
    change (D.gatesThrough b).card < (D.gatesThrough v).card at hrb
    let k := (D.gatesThrough v).card - 1
    have hk : (D.gatesThrough v).card = k + 1 := by dsimp [k]; omega
    have ha' : (D.polynomialAt a).natDegree ≤ 2 ^ k :=
      ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hb' : (D.polynomialAt b).natDegree ≤ 2 ^ k :=
      hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
    change (op.apply (D.polynomialAt a) (D.polynomialAt b)).natDegree ≤ _
    rw [hk, pow_succ]
    cases op with
    | add => exact (natDegree_add_le _ _).trans ((max_le ha' hb').trans (by omega))
    | sub => exact (natDegree_sub_le _ _).trans ((max_le ha' hb').trans (by omega))
    | mul => exact natDegree_mul_le.trans (by omega)
termination_by (D.dag.rank v).val
decreasing_by all_goals exact D.dag.operand_lt v _

/-- Degree is bounded by the count of all stored operation gates, including
unreachable gates. Repeated ports and cancellation are allowed. -/
theorem natDegree_le : D.polynomial.natDegree ≤ 2 ^ D.dag.storedGateCount := by
  apply (D.natDegree_polynomialAt_le D.output).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [OperandDAG.storedGateCount, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

def squareNode {n : ℕ} (v : Fin (n + 1)) : OperandNode Unit ℂ PolynomialOp :=
  if v.val = 0 then .input () else .gate .mul 2

/-- The input followed by n squarings, each reusing both ports. -/
def squaring (n : ℕ) : PolynomialCircuit (Fin (n + 1)) where
  dag :=
    { rankBound := n + 1
      rank := id
      node := squareNode
      operand := fun v _ => ⟨v.val - 1, by omega⟩
      operand_lt := by
        intro v i
        by_cases hv : v.val = 0
        · have : Fin 0 := Fin.cast (by simp [squareNode, hv, OperandNode.arity]) i
          exact this.elim0
        · change v.val - 1 < v.val
          omega
      outputCount := 1
      output := fun _ => Fin.last n }
  binary := by
    intro v op k h
    change squareNode v = _ at h
    unfold squareNode at h
    split at h <;> simp_all
  singleOutput := rfl

private theorem squaring_at (n : ℕ) (v : Fin (n + 1)) :
    (squaring n).polynomialAt v = X ^ (2 ^ v.val) := by
  rw [polynomialAt]
  by_cases hv : v.val = 0
  · have hn : (squaring n).dag.node v = .input () := by
      change squareNode v = _
      rw [squareNode, ite_eq_left hv]
    split
    · simp [hv]
    · rename_i c h
      rw [hn] at h
      cases h
    · rename_i op k h
      rw [hn] at h
      cases h
  · have hn : (squaring n).dag.node v = .gate .mul 2 := by
      change squareNode v = _
      rw [squareNode, ite_eq_right hv]
    split
    · rename_i input h
      rw [hn] at h
      cases h
    · rename_i c h
      rw [hn] at h
      cases h
    · rename_i op k h
      have hop : op = .mul := (OperandNode.gate.inj (hn.symm.trans h)).1.symm
      subst op
      change (squaring n).polynomialAt ⟨v.val - 1, by omega⟩ *
        (squaring n).polynomialAt ⟨v.val - 1, by omega⟩ = _
      rw [squaring_at, ← pow_add]
      congr 1
      change 2 ^ (v.val - 1) + 2 ^ (v.val - 1) = 2 ^ v.val
      have he : v.val = (v.val - 1) + 1 := by omega
      conv_rhs => rw [he, pow_succ]
      omega
termination_by v.val
decreasing_by omega

theorem polynomial_squaring (n : ℕ) : (squaring n).polynomial = X ^ (2 ^ n) :=
  squaring_at n (Fin.last n)

theorem stored_squaring (n : ℕ) : (squaring n).dag.storedGateCount = n := by
  let e : (squaring n).dag.Gate ≃ Fin n :=
    { toFun := fun v => ⟨v.val.val - 1, by
        have hn : v.val.val ≠ 0 := by
          intro hz
          have hg := v.property
          change (squareNode v.val).isGate = true at hg
          rw [squareNode, ite_eq_left hz] at hg
          cases hg
        omega⟩
      invFun := fun v => ⟨v.succ, by simp [squaring, squareNode, OperandNode.isGate]⟩
      left_inv := by
        intro v
        have hn : v.val.val ≠ 0 := by
          intro hz
          have hg := v.property
          change (squareNode v.val).isGate = true at hg
          rw [squareNode, ite_eq_left hz] at hg
          cases hg
        apply Subtype.ext
        apply Fin.ext
        change v.val.val - 1 + 1 = v.val.val
        omega
      right_inv := by intro v; apply Fin.ext; rfl }
  exact (Nat.card_congr e).trans (by simp)

def constant (c : ℂ) : PolynomialCircuit Unit where
  dag :=
    { rankBound := 1
      rank := fun _ => 0
      node := fun _ => .scalar c
      operand := fun _ i => i.elim0
      operand_lt := fun _ i => i.elim0
      outputCount := 1
      output := fun _ => () }
  binary := by simp
  singleOutput := rfl

theorem polynomial_constant (c : ℂ) : (constant c).polynomial = C c := by
  rw [polynomial, polynomialAt]
  rfl

theorem stored_constant (c : ℂ) : (constant c).dag.storedGateCount = 0 := by
  have : IsEmpty (constant c).dag.Gate := ⟨fun g => by
    simpa [constant, OperandNode.isGate] using g.property⟩
  rw [OperandDAG.storedGateCount, Nat.card_eq_fintype_card]
  exact Fintype.card_of_isEmpty

end PolynomialCircuit
end Incidence
