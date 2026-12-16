module

public import CRT.Representations.Sections.PolynomialCircuit
public import CRT.Foundations.DAG.Transport

/-! # Compatibility with the ranked complex polynomial evaluator -/

@[expose] public section

namespace Incidence.PolynomialCircuit

variable {V : Type*} [Fintype V] (D : PolynomialCircuit V)

/-- The fallback at a malformed gate is unreachable by the binary invariant. -/
noncomputable def interpret (x : ℂ) (l : OperandNode Unit ℂ PolynomialOp)
    (n : Nat) (args : Fin n → ℂ) : ℂ :=
  match l with
  | .input _ => x
  | .scalar c => c
  | .gate op _ => if h : n = 2 then
      op.apply (args (Fin.cast h.symm 0)) (args (Fin.cast h.symm 1)) else 0

/-- Every value computed by the existing ranked evaluator solves the intrinsic equations. -/
theorem solves (x : ℂ) :
    D.dag.decorated.Solves (interpret x) (fun v => (D.polynomialAt v).eval x) := by
  intro v
  change (D.polynomialAt v).eval x = interpret x (D.dag.node v) _ _
  cases e : D.dag.node v with
  | input a => exact D.eval_input e x
  | scalar c => exact D.eval_scalar e x
  | gate op n =>
    have h : D.dag.ports.arity v = 2 := by
      change (D.dag.node v).arity = 2
      rw [e, OperandNode.arity, D.binary v op n e]
    rw [D.eval_gate e, interpret, dite_eq_left h]
    rfl

theorem evaluation (x : ℂ) :
    (fun v => (D.polynomialAt v).eval x) =
      D.dag.decorated.evaluate (interpret x) D.dag.ranking.wf :=
  RootedPorts.Decorated.unique _ D.dag.ranking.wf (D.solves x) (D.dag.decorated.evaluate_solves _ _)

end Incidence.PolynomialCircuit
