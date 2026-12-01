module

public import Incidence.Unfolding
public import Incidence.OperandDAGExamples

@[expose] public section

namespace Incidence.OperandDAG.Examples

def binaryGate : sharedExample.Gate := ⟨2, rfl⟩

def binaryKind : sharedExample.incidenceSignature.Label :=
  ⟨sharedExample.gateKind binaryGate, binaryGate, rfl⟩

def binaryOccurrence : sharedExample.unfolded.Occurrence binaryKind :=
  ⟨⟨binaryGate, rfl⟩, sharedExample.copyOfPath (.root ⟨(0 : Fin 3), rfl⟩)⟩

/-- The same stored operand gives distinct unfolded vertices at ports 1 and 2. -/
theorem repeated_ports_separate :
    sharedExample.unfolded.port binaryKind (1 : Fin 3) binaryOccurrence ≠
      sharedExample.unfolded.port binaryKind (2 : Fin 3) binaryOccurrence := by
  intro h
  change Sigma.mk (β := sharedExample.UnfoldCopy) (1 : Fin 5) (_ : sharedExample.Path 1) =
    Sigma.mk (β := sharedExample.UnfoldCopy) (1 : Fin 5) (_ : sharedExample.Path 1) at h
  have paths := (Sigma.mk.inj_iff.mp h).2
  have indices := congrArg (fun p : sharedExample.Path 1 =>
    match p with
    | .root _ => 0
    | .step _ i => i.val.val) (eq_of_heq paths)
  exact (by decide : (0 : Nat) ≠ 1) indices

theorem repeated_ports_fold_together :
    sharedExample.fold.vertex PUnit.unit
        (sharedExample.unfolded.port binaryKind (1 : Fin 3) binaryOccurrence) =
      sharedExample.fold.vertex PUnit.unit
        (sharedExample.unfolded.port binaryKind (2 : Fin 3) binaryOccurrence) := by
  exact congrArg (Sigma.mk (β := sharedExample.ReachCopy) (1 : Fin 5)) (Subsingleton.elim _ _)

theorem unused_gate_omitted :
    ¬ ∃ v : sharedExample.unfolded.Vertex PUnit.unit, v.1 = 3 := by
  rintro ⟨⟨v, p⟩, rfl⟩
  exact sharedExample_counts.2.2.2.1 (sharedExample.copy_reachable p)

def nullaryGate : nullaryExample.Gate := ⟨0, rfl⟩

def nullaryKind : nullaryExample.incidenceSignature.Label :=
  ⟨nullaryExample.gateKind nullaryGate, nullaryGate, rfl⟩

def nullaryCopy (j : Fin 2) : nullaryExample.unfolded.Occurrence nullaryKind :=
  ⟨⟨nullaryGate, rfl⟩, nullaryExample.copyOfPath (.root ⟨j, rfl⟩)⟩

theorem nullary_result_is_output (j : Fin 2) :
    nullaryExample.unfolded.port nullaryKind (0 : Fin 1) (nullaryCopy j) =
      nullaryExample.unfoldedOutput j := rfl

theorem nullary_outputs_distinct :
    nullaryExample.unfoldedOutput (0 : Fin 2) ≠ nullaryExample.unfoldedOutput (1 : Fin 2) := by
  intro h
  change Sigma.mk (0 : Fin 1) (_ : nullaryExample.Path 0) =
    Sigma.mk (0 : Fin 1) (_ : nullaryExample.Path 0) at h
  have paths := (Sigma.mk.inj_iff.mp h).2
  have indices := congrArg (fun p : nullaryExample.Path 0 =>
    match p with
    | .root i => i.val.val
    | .step _ _ => 0) (eq_of_heq paths)
  exact (by decide : (0 : Nat) ≠ 1) indices

def witnessModel : Model nullaryExample.incidenceSignature where
  Vertex _ := Unit
  Occurrence r := nullaryExample.unfolded.Occurrence r
  port _ _ _ := ()

def varyingWitnesses : Assignment nullaryExample.unfolded witnessModel :=
  ⟨fun _ _ => (), fun _ e => e, fun _ _ _ => rfl⟩

/-- Even a constant vertex assignment can have different witnesses in one fold fibre. -/
theorem witness_negative_control :
    VertexCoherent nullaryExample.fold varyingWitnesses ∧
    ¬ WitnessCoherent nullaryExample.fold varyingWitnesses := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro coherent
  have sameFold :
      nullaryExample.fold.occurrence nullaryKind (nullaryCopy 0) =
        nullaryExample.fold.occurrence nullaryKind (nullaryCopy 1) :=
    congrArg (Sigma.mk (⟨nullaryGate, rfl⟩ : nullaryExample.GateAt nullaryKind))
      (Subsingleton.elim _ _)
  have h := coherent nullaryKind (nullaryCopy 0) (nullaryCopy 1) sameFold
  exact nullary_outputs_distinct (congrArg (nullaryExample.unfolded.port nullaryKind (0 : Fin 1)) h)

end Incidence.OperandDAG.Examples
