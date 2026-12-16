module

public import CRT.Foundations.DAG.Intrinsic
public import CRT.Algebraic.Affine.GraphEnergy

/-! # Endpoint incidence and energy of fully unfolded operand paths -/

@[expose] public section

namespace Incidence

open AffineGraph

variable {V : Type}

/-- Realize each consumer port as an edge from the operand to the consumer. -/
def OperandPorts.graph (P : OperandPorts V) : Graph V P.Edge where
  source e := P.operand e.1 e.2
  target e := e.1

/-- Use the existing binary endpoint signature with a supplied edge marking.
This forgets gate relations and keeps parallel edge occurrences distinct. -/
def OperandPorts.diagram (P : OperandPorts V) (b : C1 P.Edge) : Diagram signature where
  Vertex _ := V
  Occurrence r := {e : P.Edge // b e = r}
  port _ i e := P.graph.endpoint e.val i

theorem OperandPorts.presentation_diagram [Finite V] (P : OperandPorts V) (b : C1 P.Edge) :
    (P.graph.presentation b).toDiagram = P.diagram b := rfl

/-- Full path expansion duplicates leaves too. Each copy of a consumer
induces one copy of each incoming port edge. -/
def RootedPorts.forest (P : RootedPorts V) :
    Graph (Σ v, P.Path v) (Σ e : P.toOperandPorts.Edge, P.Path e.1) where
  source e := ⟨P.operand e.1.1 e.1.2, .step e.2 ⟨e.1.2,rfl⟩⟩
  target e := ⟨e.1.1,e.2⟩

/-- Pulling a potential back along the fold and summing the conductances
of copies give exactly the same energy. Unreached edges receive zero. -/
theorem RootedPorts.fold_energy (P : RootedPorts V) [Fintype V] [∀ v, Fintype (P.Path v)]
    (w : (Σ e : P.toOperandPorts.Edge, P.Path e.1) → ℝ) (x : V → ℝ) :
    P.forest.energy w (x ∘ Sigma.fst) =
      P.toOperandPorts.graph.energy (fun e => ∑ p, w ⟨e,p⟩) x := by
  unfold Graph.energy pairing
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_mul, Finset.sum_mul]
  rfl

end Incidence
