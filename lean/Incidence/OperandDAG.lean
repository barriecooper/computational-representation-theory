module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators

namespace Incidence

/-- In the gate case the label and arity describe a single producing occurrence.
Inputs and scalars have no operand ports. -/
inductive OperandNode (Input Scalar Label : Type*) where
  | input (name : Input)
  | scalar (name : Scalar)
  | gate (label : Label) (arity : Nat)

namespace OperandNode

def arity : OperandNode Input Scalar Label → Nat
  | .input _ | .scalar _ => 0
  | .gate _ n => n

def isGate : OperandNode Input Scalar Label → Bool
  | .input _ | .scalar _ => false
  | .gate .. => true

end OperandNode

/-- The rank strictly decreases along every operand edge. Outputs are indexed
occurrences and can select the same vertex more than once. -/
structure OperandDAG (V Input Scalar Label : Type*) [Fintype V] where
  rankBound : Nat
  rank : V → Fin rankBound
  node : V → OperandNode Input Scalar Label
  operand (v : V) : Fin (node v).arity → V
  operand_lt (v : V) (i : Fin (node v).arity) : rank (operand v i) < rank v
  outputCount : Nat
  output : Fin outputCount → V

namespace OperandDAG

variable {V Input Scalar Label : Type*} [Fintype V] (D : OperandDAG V Input Scalar Label)

def OutputAt (v : V) := {j : Fin D.outputCount // D.output j = v}

abbrev Port (v : V) := Fin (D.node v).arity

def PortAt (w v : V) := {i : D.Port w // D.operand w i = v}

/-- A root records its output occurrence. Extension records the last consumer
and its ordered operand port, even if several ports have the same target. -/
inductive Path : V → Type _ where
  | root {v} (j : D.OutputAt v) : Path v
  | step {w v} (p : Path w) (i : D.PortAt w v) : Path v

def pathEquiv (v : V) :
    D.Path v ≃ D.OutputAt v ⊕ (Σ w, D.PortAt w v × D.Path w) where
  toFun
    | .root j => .inl j
    | .step p i => .inr ⟨_, i, p⟩
  invFun
    | .inl j => .root j
    | .inr ⟨_, i, p⟩ => .step p i
  left_inv p := by cases p <;> rfl
  right_inv q := by rcases q with j | ⟨w, i, p⟩ <;> rfl

def Reachable (v : V) : Prop := Nonempty (D.Path v)

instance (v : V) : Finite (D.OutputAt v) :=
  Finite.of_injective (fun j : D.OutputAt v => j.val) Subtype.val_injective

instance (w v : V) : Finite (D.PortAt w v) :=
  Finite.of_injective (fun i : D.PortAt w v => i.val) Subtype.val_injective

instance finitePath (v : V) : Finite (D.Path v) := by
  let (w : V) : Finite (D.PortAt w v × D.Path w) := by
    by_cases h : Nonempty (D.PortAt w v)
    · have := finitePath w
      infer_instance
    · have : IsEmpty (D.PortAt w v) := not_nonempty_iff.mp h
      exact Finite.of_injective Prod.fst (fun x => isEmptyElim x.1)
  exact Finite.of_equiv _ (D.pathEquiv v).symm
termination_by D.rankBound - (D.rank v).val
decreasing_by
  obtain ⟨i⟩ := h
  have bound := (D.rank w).isLt
  have edge := D.operand_lt w i.val
  rw [i.property] at edge
  change (D.rank v).val < (D.rank w).val at edge
  omega

noncomputable instance (v : V) : Fintype (D.Path v) := Fintype.ofFinite _

noncomputable def multiplicity (v : V) : Nat := Nat.card (D.Path v)

theorem multiplicity_eq_zero_iff (v : V) :
    D.multiplicity v = 0 ↔ ¬ D.Reachable v := by
  rw [multiplicity, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff, Reachable, not_nonempty_iff]

theorem multiplicity_recurrence (v : V) :
    D.multiplicity v = Nat.card (D.OutputAt v) +
      ∑ w, Nat.card (D.PortAt w v) * D.multiplicity w := by
  rw [multiplicity, Nat.card_congr (D.pathEquiv v), Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_prod, multiplicity]

noncomputable instance (w v : V) : Fintype (D.PortAt w v) := Fintype.ofFinite _

/-- Equivalently, sum once per incoming consumer port. -/
theorem multiplicity_recurrence_ports (v : V) :
    D.multiplicity v = Nat.card (D.OutputAt v) +
      ∑ p : Σ w, D.PortAt w v, D.multiplicity p.1 := by
  rw [D.multiplicity_recurrence v, Fintype.sum_sigma]
  simp [Nat.card_eq_fintype_card]

def Gate := {v : V // (D.node v).isGate = true}

/-- A gate occurrence is a path ending at a gate result, paired with that result. -/
def GateOccurrence := Σ g : D.Gate, D.Path g.val

noncomputable instance : Fintype D.Gate := by
  haveI : Finite D.Gate :=
    Finite.of_injective (fun g : D.Gate => g.val) Subtype.val_injective
  exact Fintype.ofFinite _

instance : Finite D.GateOccurrence := by
  unfold GateOccurrence
  infer_instance

noncomputable instance : Fintype D.GateOccurrence :=
  inferInstanceAs (Fintype (Σ g : D.Gate, D.Path g.val))

noncomputable def storedGateCount : Nat := Nat.card D.Gate

noncomputable def unfoldedGateCount : Nat := Nat.card D.GateOccurrence

theorem unfoldedGateCount_eq :
    D.unfoldedGateCount = ∑ g : D.Gate, D.multiplicity g.val := by
  classical
  exact Nat.card_sigma

/-- Weight each gate copy by the weight of its source, which may include both
the producing occurrence and the result vertex. -/
noncomputable def unfoldedGateCost (weight : D.Gate → Nat) : Nat :=
  ∑ p : D.GateOccurrence, weight p.1

theorem unfoldedGateCost_eq (weight : D.Gate → Nat) :
    D.unfoldedGateCost weight = ∑ g : D.Gate, D.multiplicity g.val * weight g := by
  classical
  change (∑ p : Σ g : D.Gate, D.Path g.val, weight p.1) = _
  rw [Fintype.sum_sigma]
  simp [multiplicity, Nat.card_eq_fintype_card]

end OperandDAG
end Incidence
