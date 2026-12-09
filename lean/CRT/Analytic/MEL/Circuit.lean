module

public import CRT.Representations.Sections.IntrinsicCost
public import CRT.Foundations.DAG.Syntax
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

inductive MELGate
  | mul | exp | log

abbrev MELGate.arity : MELGate → ℕ
  | .mul => 2
  | .exp | .log => 1

structure MELCircuit (V : Type) [Fintype V] where
  dag : OperandDAG V Unit ℂ MELGate
  arity_eq : ∀ {v op n}, dag.node v = .gate op n → n = op.arity
  singleOutput : dag.outputCount = 1
  scale : ∀ v, dag.Port v → ℂˣ
  outputScale : ℂˣ

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

def output : V := D.dag.output ⟨0, by simp [D.singleOutput]⟩

def port {v op n} (h : D.dag.node v = .gate op n) (i : Fin op.arity) :
    D.dag.Port v :=
  Fin.cast (by rw [h, OperandNode.arity, D.arity_eq h]) i

def arg (a : V → ℂ → ℂ) {v op n} (h : D.dag.node v = .gate op n)
    (i : Fin op.arity) (x : ℂ) : ℂ :=
  D.scale v (D.port h i) * a (D.dag.operand v (D.port h i)) x

structure Satisfies (a : V → ℂ → ℂ) (v : V) (x : ℂ) : Prop where
  input_eq : ∀ u, D.dag.node v = .input u → a v x = x
  scalar_eq : ∀ c, D.dag.node v = .scalar c → a v x = c
  mul_eq : ∀ n (h : D.dag.node v = .gate .mul n), a v x = D.arg a h 0 x * D.arg a h 1 x
  exp_eq : ∀ n (h : D.dag.node v = .gate .exp n), a v x = exp (D.arg a h 0 x)
  log_eq : ∀ n (h : D.dag.node v = .gate .log n), exp (a v x) = D.arg a h 0 x

structure Assignment (U : Set ℂ) (f : ℂ → ℂ) where
  value : V → ℂ → ℂ
  holo : ∀ v, D.dag.Reachable v → DifferentiableOn ℂ (value v) U
  equation : ∀ v, D.dag.Reachable v → ∀ x ∈ U, D.Satisfies value v x
  readout : ∀ x ∈ U, (D.outputScale : ℂ) * value D.output x = f x

theorem output_reachable : D.dag.Reachable D.output :=
  ⟨.root ⟨⟨0, by simp [D.singleOutput]⟩, rfl⟩⟩

theorem operand_reachable {v : V} (hv : D.dag.Reachable v) (i : D.dag.Port v) :
    D.dag.Reachable (D.dag.operand v i) :=
  hv.elim fun p => ⟨.step p ⟨i, rfl⟩⟩

/-- Keeping only the output cone can only discard stored gates. -/
theorem reachable_gate_count_le_stored :
    Nat.card {g : D.dag.Gate // D.dag.Reachable g.val} ≤ D.dag.storedGateCount :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end MELCircuit

structure MELTemplate where
  Vertex : Type
  [finiteVertex : Fintype Vertex]
  circuit : MELCircuit Vertex

attribute [instance] MELTemplate.finiteVertex

/-- Stored charge counts every gate once. Only the output cone needs a
holomorphic lift, and logarithms are specified by the exponential relation. -/
noncomputable def melClass : WitnessClass ℂ ℂ where
  Template := MELTemplate
  cost t := t.circuit.dag.storedGateCount
  realizes t U f := Nonempty (t.circuit.Assignment U f)
  restrict hs := fun ⟨a⟩ => ⟨⟨a.value, fun v hv => (a.holo v hv).mono hs,
    fun v hv _ hx => a.equation v hv _ (hs hx), fun _ hx => a.readout _ (hs hx)⟩⟩
  congr he := fun ⟨a⟩ => ⟨{ a with readout := fun x hx => (a.readout x hx).trans (he hx) }⟩

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

noncomputable def gatesThrough (v : V) : Finset D.dag.Gate :=
  Finset.univ.filter fun g => D.dag.rank g.val ≤ D.dag.rank v

/-- A gate's layer counts all stored gates at rank at most its rank. Equal
ranks need no ordering because an operand edge strictly decreases rank. -/
noncomputable def layer (v : V) : ℕ := (D.gatesThrough v).card

theorem layer_le_stored (v : V) : D.layer v ≤ D.dag.storedGateCount := by
  rw [layer, OperandDAG.storedGateCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

theorem mem_gatesThrough {v : V} {g : D.dag.Gate} :
    g ∈ D.gatesThrough v ↔ D.dag.rank g.val ≤ D.dag.rank v := by
  unfold gatesThrough
  rw [Finset.mem_filter]
  simp

theorem layer_pos {v op n} (h : D.dag.node v = .gate op n) : 0 < D.layer v := by
  apply Finset.card_pos.mpr
  exact ⟨⟨v, by simp [h, OperandNode.isGate]⟩, D.mem_gatesThrough.mpr le_rfl⟩

theorem operand_layer_lt {v op n} (h : D.dag.node v = .gate op n) (i : D.dag.Port v) :
    D.layer (D.dag.operand v i) < D.layer v := by
  classical
  have hr := D.dag.operand_lt v i
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [gatesThrough, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.trans hr.le
  · intro he
    let g : D.dag.Gate := ⟨v, by simp [h, OperandNode.isGate]⟩
    have hg : g ∈ D.gatesThrough v := D.mem_gatesThrough.mpr le_rfl
    rw [← he] at hg
    exact (not_le_of_gt hr) (D.mem_gatesThrough.mp hg)

end MELCircuit

end Incidence
