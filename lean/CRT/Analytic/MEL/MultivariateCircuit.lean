module

public import CRT.Analytic.MEL.MultivariateSlices

@[expose] public section

namespace Incidence

open Set Complex

/-- The existing ranked operand DAG with one input label per coordinate. -/
structure MELMultivariateCircuit (r : ℕ) (V : Type) [Fintype V] where
  dag : OperandDAG V (Fin r) ℂ MELGate
  arity_eq : ∀ {v op n}, dag.node v = .gate op n → n = op.arity
  singleOutput : dag.outputCount = 1
  scale : ∀ v, dag.Port v → ℂˣ
  outputScale : ℂˣ

namespace MELMultivariateCircuit

variable {V : Type} [Fintype V] (D : MELMultivariateCircuit r V)

def output : V := D.dag.output ⟨0, by simp [D.singleOutput]⟩

def port {v op n} (h : D.dag.node v = .gate op n) (i : Fin op.arity) : D.dag.Port v :=
  Fin.cast (by rw [h, OperandNode.arity, D.arity_eq h]) i

def arg (a : V → MELCoordinates r → ℂ) {v op n} (h : D.dag.node v = .gate op n)
    (i : Fin op.arity) (z : MELCoordinates r) : ℂ :=
  D.scale v (D.port h i) * a (D.dag.operand v (D.port h i)) z

structure Satisfies (a : V → MELCoordinates r → ℂ) (v : V) (z : MELCoordinates r) : Prop where
  input_eq : ∀ i, D.dag.node v = .input i → a v z = z i
  scalar_eq : ∀ c, D.dag.node v = .scalar c → a v z = c
  mul_eq : ∀ n (h : D.dag.node v = .gate .mul n), a v z = D.arg a h 0 z * D.arg a h 1 z
  exp_eq : ∀ n (h : D.dag.node v = .gate .exp n), a v z = exp (D.arg a h 0 z)
  log_eq : ∀ n (h : D.dag.node v = .gate .log n), exp (a v z) = D.arg a h 0 z

structure Assignment (U : Set (MELCoordinates r)) (f : MELCoordinates r → ℂ) where
  value : V → MELCoordinates r → ℂ
  holo : ∀ v, D.dag.Reachable v → DifferentiableOn ℂ (value v) U
  equation : ∀ v, D.dag.Reachable v → ∀ z ∈ U, D.Satisfies value v z
  readout : ∀ z ∈ U, (D.outputScale : ℂ) * value D.output z = f z

def IsReachableMul (v : V) : Prop :=
  D.dag.Reachable v ∧ ∃ n, D.dag.node v = .gate .mul n

theorem output_reachable : D.dag.Reachable D.output :=
  ⟨.root ⟨⟨0, by simp [D.singleOutput]⟩, rfl⟩⟩

theorem operand_reachable {v : V} (hv : D.dag.Reachable v) (i : D.dag.Port v) :
    D.dag.Reachable (D.dag.operand v i) :=
  hv.elim fun p => ⟨.step p ⟨i, rfl⟩⟩

theorem arg_holomorphic {U f} (a : D.Assignment U f) {v op n} (hv : D.dag.Reachable v)
    (h : D.dag.node v = .gate op n) (i : Fin op.arity) :
    DifferentiableOn ℂ (D.arg a.value h i) U :=
  (a.holo _ (D.operand_reachable hv (D.port h i))).const_mul _

end MELMultivariateCircuit
end Incidence
