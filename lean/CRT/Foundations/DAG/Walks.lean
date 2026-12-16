module

public import CRT.Foundations.DAG.Transport

/-! # Comparison with walks in the underlying directed multigraph -/

@[expose] public section

namespace Incidence

variable {V W : Type*}

/-- Conversely, the sigma-port graph comes with its own ordering witness. -/
def OperandPorts.ordering (P : OperandPorts V) : P.graph.Ordering where
  arity := P.arity
  incoming v :=
    { toFun := fun i => ⟨⟨v,i⟩,rfl⟩
      invFun := fun e => Fin.cast (congrArg P.arity (show e.val.1 = v from e.property)) e.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨u,i⟩,e⟩
        change u = v at e
        subst v
        rfl }

theorem OperandPorts.ordering_ports (P : OperandPorts V) : P.ordering.ports = P := rfl

namespace RootedPorts

variable {P : RootedPorts V} {Q : RootedPorts W}

abbrev Walk (P : RootedPorts V) := P.toOperandPorts.graph.Walk P.output

def toWalk {v : V} : P.Path v → P.Walk v
  | .root j => j.property ▸ AffineGraph.Graph.Walk.root j.val
  | .step p i => i.property ▸
      AffineGraph.Graph.Walk.step (toWalk p) ⟨_,i.val⟩ rfl

def ofWalk {v : V} : P.Walk v → P.Path v
  | .root j => .root ⟨j,rfl⟩
  | .step p ⟨w,i⟩ h => .step (ofWalk p) (by
      change w = _ at h
      cases h
      exact ⟨i,rfl⟩)

/-- Each selected output and each edge identity is retained. -/
def walkEquiv (P : RootedPorts V) (v : V) : P.Path v ≃ P.Walk v where
  toFun := toWalk
  invFun := ofWalk
  left_inv p := by
    induction p with
    | root j =>
      obtain ⟨j,rfl⟩ := j
      rfl
    | step p i ih =>
      obtain ⟨i,rfl⟩ := i
      exact congrArg (fun q => Path.step q ⟨i,rfl⟩) ih
  right_inv p := by
    induction p with
    | root j => rfl
    | @step w p e h ih =>
      obtain ⟨u,i⟩ := e
      change u = w at h
      subst w
      exact congrArg (fun q => AffineGraph.Graph.Walk.step q ⟨u,i⟩ rfl) ih

private theorem fin_heq {n m : Nat} {i : Fin n} {j : Fin m} (h : n = m)
    (e : i.val = j.val) : HEq i j := by
  subst m
  exact heq_of_eq (Fin.ext e)

/-- Ordered renamings are invertible even on the bare edge type. -/
def Renaming.graphIso (e : Renaming P Q) :
    P.toOperandPorts.graph.Iso Q.toOperandPorts.graph where
  vertex := e.vertices
  edge :=
    { toFun := e.forward.graphMap.edge
      invFun := e.backward.graphMap.edge
      left_inv := by
        rintro ⟨v,i⟩
        exact Sigma.ext (e.left v) (fin_heq (congrArg P.arity (e.left v)) rfl)
      right_inv := by
        rintro ⟨v,i⟩
        exact Sigma.ext (e.right v) (fin_heq (congrArg Q.arity (e.right v)) rfl) }
  source := e.forward.graphMap.source
  target := e.forward.graphMap.target

end RootedPorts
end Incidence
