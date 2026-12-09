module

public import CRT.Boolean.Circuits.Core
public import CRT.Foundations.DAG.Syntax

@[expose] public section

namespace Incidence.BooleanCircuit

inductive Gate where
  | and | or | not

def Gate.arity : Gate → Nat
  | .and | .or => 2
  | .not => 1

theorem gatePort_lt {g : Gate} {k p : Nat} (h : k = g.arity) (hp : p < g.arity) :
    p < (OperandNode.gate g k : OperandNode (Fin m) Bool Gate).arity := by
  simpa [OperandNode.arity, h] using hp

/-- Convert an OperandDAG row whose stated arity matches the Boolean gate label. -/
def decodeRow (node : OperandNode (Fin m) Bool Gate)
    (operand : Fin node.arity → V)
    (valid : ∀ g k, node = .gate g k → k = g.arity) : Node (Fin m) V :=
  match node with
  | .input i => .input i
  | .scalar b => .constant b
  | .gate .and k =>
    .and (operand ⟨0, gatePort_lt (valid .and k rfl) (by decide)⟩)
      (operand ⟨1, gatePort_lt (valid .and k rfl) (by decide)⟩)
  | .gate .or k =>
    .or (operand ⟨0, gatePort_lt (valid .or k rfl) (by decide)⟩)
      (operand ⟨1, gatePort_lt (valid .or k rfl) (by decide)⟩)
  | .gate .not k =>
    .not (operand ⟨0, gatePort_lt (valid .not k rfl) (by decide)⟩)

theorem decodeRow_operands (node : OperandNode (Fin m) Bool Gate)
    (operand : Fin node.arity → V)
    (valid : ∀ g k, node = .gate g k → k = g.arity) :
    (decodeRow node operand valid).operands = (List.finRange node.arity).map operand := by
  cases node with
  | input | scalar => rfl
  | gate g k =>
    have hk := valid g k rfl
    subst k
    cases g <;> rfl

def Circuit.ofOperandDAG [Fintype V] (D : OperandDAG V (Fin m) Bool Gate)
    (e : V ≃ Fin n) (one : D.outputCount = 1)
    (valid : ∀ v g k, D.node v = .gate g k → k = g.arity) : Circuit m n :=
  Circuit.reindex e (fun v => decodeRow (D.node v) (D.operand v) (valid v))
    (D.output ⟨0, by omega⟩) (fun v => (D.rank v).val) D.rankBound
    (fun v => (D.rank v).isLt) (by
      intro v u hu
      rw [decodeRow_operands, List.mem_map] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact D.operand_lt v i)

end Incidence.BooleanCircuit
