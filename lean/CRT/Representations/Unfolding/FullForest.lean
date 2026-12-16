module

public import CRT.Representations.Unfolding.Unfolding
public import CRT.Foundations.DAG.Transport

/-! # Descent from all output paths via the shared-leaf presentation -/

@[expose] public section

namespace Incidence.OperandDAG

variable {V I S L : Type*} [Fintype V] (D : OperandDAG V I S L)

/-- Every use of an input or scalar now has its own vertex. -/
def full := D.incidence D.Path (fun _ i => D.extendPath i)

private theorem cast_apply {α β : Type u} (h : α = β) (k : (α ≃ α) = (β ≃ α)) (p : α) :
    (cast k (Equiv.refl α)) (cast h p) = p := by
  cases h
  rfl

theorem gate_path_copy (g : D.Gate) (p : D.Path g.val) :
    D.gateCopyEquiv g (D.copyOfPath p) = p := by
  simp [gateCopyEquiv, copyOfPath, g.property]
  exact cast_apply _ _ p

/-- Only the leaf fibres are collapsed. Gate occurrences retain their path. -/
def shareLeaves : Hom D.full.toDiagram D.unfolded.toDiagram :=
  D.mapCopies (fun _ p => D.copyOfPath p) (by
    intro v i p
    unfold extendCopy
    rw [D.gate_path_copy ⟨v, D.gate_of_operand i⟩ p])

theorem copy_surjective (v : V) : Function.Surjective (@copyOfPath _ _ _ _ _ D v) := by
  intro c
  by_cases h : (D.node v).isGate = true
  · let g : D.Gate := ⟨v,h⟩
    exact ⟨D.gateCopyEquiv g c, (D.gateCopyEquiv g).injective (D.gate_path_copy g _)⟩
  · obtain ⟨p⟩ := D.copy_reachable c
    exact ⟨p, (D.leafCopyEquiv v h).injective (Subsingleton.elim _ _)⟩

theorem shareLeaves_surjective : D.shareLeaves.Surjective := by
  constructor
  · rintro _ ⟨v,c⟩
    obtain ⟨p,rfl⟩ := D.copy_surjective v c
    exact ⟨⟨v,p⟩,rfl⟩
  · rintro _ ⟨g,c⟩
    obtain ⟨p,rfl⟩ := D.copy_surjective _ c
    exact ⟨⟨g,p⟩,rfl⟩

def fullOutput (j : Fin D.outputCount) : D.full.Vertex PUnit.unit :=
  ⟨D.output j, .root ⟨j,rfl⟩⟩

theorem shareLeaves_output (j : Fin D.outputCount) :
    D.shareLeaves.vertex PUnit.unit (D.fullOutput j) = D.unfoldedOutput j := rfl

/-- Fold all path copies, through the old map on shared leaves. -/
def fullFold : Hom D.full.toDiagram D.reachable.toDiagram := D.fold.comp D.shareLeaves

theorem fullFold_surjective : D.fullFold.Surjective := by
  exact ⟨fun s => (D.fold_surjective.1 s).comp (D.shareLeaves_surjective.1 s),
    fun r => (D.fold_surjective.2 r).comp (D.shareLeaves_surjective.2 r)⟩

theorem fullFold_output (j : Fin D.outputCount) :
    D.fullFold.vertex PUnit.unit (D.fullOutput j) = D.reachableOutput j := D.fold_output j

/-- Arbitrary model witnesses must agree as well as the vertex values. -/
noncomputable def fullAssignments (M : Model D.incidenceSignature) :
    Assignment D.reachable M ≃ {a : Assignment D.full M //
      VertexCoherent D.fullFold a ∧ WitnessCoherent D.fullFold a} :=
  restrictionEquiv D.fullFold_surjective M

theorem staged_pullback (M : Model D.incidenceSignature) (a : Assignment D.reachable M) :
    (D.fullAssignments M a).val = (D.unfoldedAssignments M a).val.restrict D.shareLeaves := rfl

end Incidence.OperandDAG
