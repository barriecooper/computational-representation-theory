module

public import CRT.Foundations.DAG.Syntax
public import CRT.Foundations.Presentations.Cost
public import CRT.Representations.Unfolding.Descent

@[expose] public section

open scoped BigOperators

namespace Incidence.OperandDAG

universe m v

variable {V : Type v} {Input Scalar Label : Type*} [Fintype V]
  (D : OperandDAG V Input Scalar Label)

/-- The operation name and operand arity distinguish the gate relations. -/
def gateKind (g : D.Gate) : Label × Nat :=
  match hNode : D.node g.val with
  | .gate label n => (label, n)
  | .input _ | .scalar _ => False.elim (by
      have h := g.property
      simp_all [OperandNode.isGate])

theorem gateKind_arity (g : D.Gate) : (D.gateKind g).2 = (D.node g.val).arity := by
  have h := g.property
  unfold gateKind
  split <;> simp_all [OperandNode.arity, OperandNode.isGate]

/-- Use a single value sort and only relation labels actually used by the DAG.
Port zero is the result and successor ports are the ordered operands. -/
abbrev incidenceSignature : Signature where
  VSort := PUnit
  Label := Set.range D.gateKind
  finiteSort := inferInstance
  finiteLabel := Finite.of_surjective
    (fun g : D.Gate => (⟨D.gateKind g, g, rfl⟩ : Set.range D.gateKind))
    (by rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩)
  arity r := r.val.2 + 1
  sort _ _ := PUnit.unit

def GateAt (r : D.incidenceSignature.Label) := {g : D.Gate // D.gateKind g = r.val}

instance (r : D.incidenceSignature.Label) : Finite (D.GateAt r) := by
  unfold GateAt
  infer_instance

def operandIndex {r : D.incidenceSignature.Label} (g : D.GateAt r)
    (i : Fin r.val.2) : D.Port g.val.val :=
  i.cast ((congrArg Prod.snd g.property).symm.trans (D.gateKind_arity g.val))

/-- A vertex together with its copy index. Occurrences carry the copy index of
their result. Inputs and scalars retain their source names via the vertex projection.
Scalar values can be fixed on these named boundary vertices in a model. The
signature itself contains gate relations. -/
def incidence (Copy : V → Type*) [∀ v, Finite (Copy v)]
    (extend : ∀ v (i : D.Port v), Copy v → Copy (D.operand v i)) :
    Presentation D.incidenceSignature where
  Vertex _ := Σ v, Copy v
  Occurrence r := Σ g : D.GateAt r, Copy g.val.val
  port _ i e := Fin.cases ⟨e.1.val.val, e.2⟩ (fun j =>
    ⟨D.operand _ (D.operandIndex e.1 j), extend _ (D.operandIndex e.1 j) e.2⟩) i
  finiteVertex _ := inferInstance
  finiteOccurrence _ := inferInstance

theorem incidence_result_port (Copy : V → Type*) [∀ v, Finite (Copy v)]
    (extend : ∀ v (i : D.Port v), Copy v → Copy (D.operand v i))
    (r : D.incidenceSignature.Label) (e : (D.incidence Copy extend).Occurrence r) :
    (D.incidence Copy extend).port r 0 e = ⟨e.1.val.val, e.2⟩ := by
  simp [incidence]

theorem incidence_operand_port (Copy : V → Type*) [∀ v, Finite (Copy v)]
    (extend : ∀ v (i : D.Port v), Copy v → Copy (D.operand v i))
    (r : D.incidenceSignature.Label) (e : (D.incidence Copy extend).Occurrence r)
    (i : Fin r.val.2) :
    (D.incidence Copy extend).port r i.succ e =
      ⟨D.operand _ (D.operandIndex e.1 i), extend _ (D.operandIndex e.1 i) e.2⟩ := by
  simp [incidence]

def stored := D.incidence (fun _ => Unit) (fun _ _ _ => ())

def ReachCopy (x : V) := Subtype fun (_ : PUnit.{v + 1}) => D.Reachable x

instance (v : V) : Subsingleton (D.ReachCopy v) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim a.val b.val)⟩

instance (v : V) : Finite (D.ReachCopy v) :=
  Finite.of_injective (fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)

def extendPath {v : V} (i : D.Port v) (p : D.Path v) : D.Path (D.operand v i) :=
  .step p ⟨i, rfl⟩

def reachable := D.incidence D.ReachCopy (fun _ i p =>
  ⟨PUnit.unit, p.property.elim fun path => ⟨D.extendPath i path⟩⟩)

def UnfoldCopy (v : V) :=
  if (D.node v).isGate = true then D.Path v else D.ReachCopy v

instance (v : V) : Finite (D.UnfoldCopy v) := by
  unfold UnfoldCopy
  split <;> infer_instance

def copyOfPath {v : V} (p : D.Path v) : D.UnfoldCopy v := by
  unfold UnfoldCopy
  split
  · exact p
  · exact ⟨PUnit.unit, ⟨p⟩⟩

theorem copy_reachable {v : V} (p : D.UnfoldCopy v) : D.Reachable v := by
  unfold UnfoldCopy at p
  split at p
  · exact ⟨p⟩
  · exact p.property

def gateCopyEquiv (g : D.Gate) : D.UnfoldCopy g.val ≃ D.Path g.val := by
  simp only [UnfoldCopy, g.property, ite_true]
  exact Equiv.refl _

theorem gate_of_operand {v : V} (i : D.Port v) :
    (D.node v).isGate = true := by
  have hi := i.isLt
  cases h : D.node v <;> simp_all [OperandNode.arity, OperandNode.isGate]

def extendCopy {v : V} (i : D.Port v) (p : D.UnfoldCopy v) :
    D.UnfoldCopy (D.operand v i) :=
  D.copyOfPath (D.extendPath i (D.gateCopyEquiv ⟨v, gate_of_operand D i⟩ p))

def unfolded := D.incidence D.UnfoldCopy (fun _ => D.extendCopy)

/-- A map of copy indices preserves ports when it commutes with operand extension. -/
def mapCopies {A B : V → Type*} [∀ v, Finite (A v)] [∀ v, Finite (B v)]
    {a : ∀ v (i : D.Port v), A v → A (D.operand v i)}
    {b : ∀ v (i : D.Port v), B v → B (D.operand v i)}
    (f : ∀ v, A v → B v)
    (h : ∀ v i p, f _ (a v i p) = b v i (f v p)) :
    Hom (D.incidence A a).toDiagram (D.incidence B b).toDiagram where
  vertex _ p := ⟨p.1, f _ p.2⟩
  occurrence _ p := ⟨p.1, f _ p.2⟩
  port r i p := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change Sigma.mk _ (f _ (a _ _ p.2)) = Sigma.mk _ (b _ _ (f _ p.2))
      rw [h]

def reachableInclusion : Hom D.reachable.toDiagram D.stored.toDiagram :=
  D.mapCopies (fun _ _ => ()) (fun _ _ _ => rfl)

theorem reachableInclusion_injective :
    (∀ s, Function.Injective (D.reachableInclusion.vertex s)) ∧
    (∀ r, Function.Injective (D.reachableInclusion.occurrence r)) := by
  constructor
  · rintro _ ⟨v, p⟩ ⟨w, q⟩ h
    have source : v = w := congrArg Sigma.fst h
    subst w
    exact congrArg (Sigma.mk v) (Subsingleton.elim _ _)
  · rintro _ ⟨g, p⟩ ⟨k, q⟩ h
    have source : g = k := congrArg Sigma.fst h
    subst k
    exact congrArg (Sigma.mk g) (Subsingleton.elim _ _)

def fold : Hom D.unfolded.toDiagram D.reachable.toDiagram :=
  D.mapCopies (fun _ p => ⟨PUnit.unit, D.copy_reachable p⟩) (fun _ _ _ => Subsingleton.elim _ _)

theorem fold_surjective : D.fold.Surjective := by
  constructor
  · rintro _ ⟨v, p⟩
    obtain ⟨path⟩ := p.property
    exact ⟨⟨v, D.copyOfPath path⟩, congrArg (Sigma.mk v) (Subsingleton.elim _ _)⟩
  · rintro _ ⟨g, p⟩
    obtain ⟨path⟩ := p.property
    exact ⟨⟨g, D.copyOfPath path⟩, congrArg (Sigma.mk g) (Subsingleton.elim _ _)⟩

def storedOutput (j : Fin D.outputCount) : D.stored.Vertex PUnit.unit := ⟨D.output j, ()⟩

def unfoldedOutput (j : Fin D.outputCount) : D.unfolded.Vertex PUnit.unit :=
  ⟨D.output j, D.copyOfPath (.root ⟨j, rfl⟩)⟩

def reachableOutput (j : Fin D.outputCount) : D.reachable.Vertex PUnit.unit :=
  ⟨D.output j, ⟨PUnit.unit, ⟨.root ⟨j, rfl⟩⟩⟩⟩

theorem fold_output (j : Fin D.outputCount) :
    D.fold.vertex PUnit.unit (D.unfoldedOutput j) = D.reachableOutput j :=
  congrArg (Sigma.mk (D.output j)) (Subsingleton.elim _ _)

theorem reachableInclusion_output (j : Fin D.outputCount) :
    D.reachableInclusion.vertex PUnit.unit (D.reachableOutput j) = D.storedOutput j := rfl

/-- All occurrence fibres together are the existing type of gate paths. -/
def occurrenceEquiv :
    (Σ r, D.unfolded.Occurrence r) ≃ D.GateOccurrence where
  toFun p := ⟨p.2.1.val, D.gateCopyEquiv _ p.2.2⟩
  invFun p := ⟨⟨D.gateKind p.1, p.1, rfl⟩, ⟨p.1, rfl⟩, (D.gateCopyEquiv _).symm p.2⟩
  left_inv := by
    rintro ⟨⟨r, hr⟩, ⟨g, h⟩, p⟩
    change D.gateKind g = r at h
    subst r
    simp
  right_inv := by
    rintro ⟨g, p⟩
    simp
    rfl

def GateResult :=
  {p : D.unfolded.Vertex PUnit.unit // (D.node p.1).isGate = true}

def SharedLeaf :=
  {v : V // (D.node v).isGate ≠ true ∧ D.Reachable v}

instance : Finite D.SharedLeaf := by
  unfold SharedLeaf
  infer_instance

/-- Gate result vertices and producing occurrences use the same path index. -/
def resultEquiv : D.GateResult ≃ D.GateOccurrence where
  toFun p := ⟨⟨p.val.1, p.property⟩, D.gateCopyEquiv _ p.val.2⟩
  invFun p := ⟨⟨p.1.val, (D.gateCopyEquiv _).symm p.2⟩, p.1.property⟩
  left_inv := by
    rintro ⟨⟨v, p⟩, h⟩
    simp
    rfl
  right_inv := by
    rintro ⟨⟨v, h⟩, p⟩
    simp
    rfl

theorem unfolded_occurrence_count :
    Nat.card (Σ r, D.unfolded.Occurrence r) = D.unfoldedGateCount :=
  Nat.card_congr D.occurrenceEquiv

theorem unfolded_result_count : Nat.card D.GateResult = D.unfoldedGateCount :=
  Nat.card_congr D.resultEquiv

/-- Every reachable non-gate vertex has a single copy, even when it has
several output-to-leaf paths. -/
def leafCopyEquiv (v : V) (h : (D.node v).isGate ≠ true) :
    D.UnfoldCopy v ≃ D.ReachCopy v := by
  simp only [UnfoldCopy, ite_eq_right h]
  exact Equiv.refl _

def vertexEquiv : D.unfolded.Vertex PUnit.unit ≃ D.GateOccurrence ⊕ D.SharedLeaf := by
  classical
  refine (Equiv.sumCompl (fun p : D.unfolded.Vertex PUnit.unit => (D.node p.1).isGate = true)).symm.trans
    (Equiv.sumCongr D.resultEquiv ?_)
  exact
    { toFun := fun p => ⟨p.val.1, p.property, (D.leafCopyEquiv _ p.property p.val.2).property⟩
      invFun := fun v => ⟨⟨v.val, (D.leafCopyEquiv _ v.property.1).symm ⟨PUnit.unit, v.property.2⟩⟩,
        v.property.1⟩
      left_inv := by
        rintro ⟨⟨v, p⟩, h⟩
        apply Subtype.ext
        apply congrArg (Sigma.mk v)
        change (D.leafCopyEquiv v h).symm
          ⟨PUnit.unit, (D.leafCopyEquiv v h p).property⟩ = p
        rw [show (⟨PUnit.unit, (D.leafCopyEquiv v h p).property⟩ : D.ReachCopy v) =
          D.leafCopyEquiv v h p from Subsingleton.elim _ _]
        exact (D.leafCopyEquiv v h).symm_apply_apply p
      right_inv := by intro v; rfl }

theorem unfolded_vertex_count :
    Nat.card (D.unfolded.Vertex PUnit.unit) = D.unfoldedGateCount + Nat.card D.SharedLeaf := by
  rw [Nat.card_congr D.vertexEquiv, Nat.card_sum, unfoldedGateCount]

/-- Stored incidence cost after unfolding, with each gate result and its
occurrence charged per path and each reachable leaf charged once. -/
theorem unfolded_storedCost (w : Weights D.incidenceSignature) :
    storedCost w D.unfolded =
      D.unfoldedGateCost (fun g => w.vertex PUnit.unit +
        w.occurrence ⟨D.gateKind g, g, rfl⟩) +
      w.vertex PUnit.unit * Nat.card D.SharedLeaf := by
  classical
  let := D.incidenceSignature.finiteLabel
  let : Fintype D.incidenceSignature.Label := Fintype.ofFinite _
  let (r : D.incidenceSignature.Label) : Fintype (D.unfolded.Occurrence r) :=
    let := D.unfolded.finiteOccurrence r
    Fintype.ofFinite _
  have occurrences :
      (∑ r, w.occurrence r * Nat.card (D.unfolded.Occurrence r)) =
        ∑ g : D.GateOccurrence, w.occurrence ⟨D.gateKind g.1, g.1, rfl⟩ := by
    calc
      _ = ∑ p : Σ r, D.unfolded.Occurrence r, w.occurrence p.1 := by
        rw [Fintype.sum_sigma]
        simp [Nat.card_eq_fintype_card, Nat.mul_comm]
      _ = _ := by
        apply Fintype.sum_equiv D.occurrenceEquiv
        rintro ⟨⟨r, hr⟩, ⟨g, h⟩, p⟩
        change D.gateKind g = r at h
        subst r
        rfl
  let : Finite D.incidenceSignature.VSort := D.incidenceSignature.finiteSort
  let : Fintype D.incidenceSignature.VSort := Fintype.ofFinite _
  have vertices :
      (∑ s, w.vertex s * Nat.card (D.unfolded.Vertex s)) =
        w.vertex PUnit.unit * Nat.card (D.unfolded.Vertex PUnit.unit) := by
    exact Fintype.sum_eq_single PUnit.unit (fun s ne => (ne (Subsingleton.elim _ _)).elim)
  unfold storedCost
  rw [vertices, D.unfolded_vertex_count, occurrences, Nat.mul_add]
  unfold unfoldedGateCost
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    unfoldedGateCount, Nat.card_eq_fintype_card, Nat.cast_id]
  ac_rfl

/-- Descent for the retained DAG with both value and witness coherence. -/
noncomputable def unfoldedAssignments (M : Model.{_, m} D.incidenceSignature) :
    Assignment D.reachable M ≃
      {f : Assignment D.unfolded M // VertexCoherent D.fold f ∧ WitnessCoherent D.fold f} :=
  restrictionEquiv D.fold_surjective M

end Incidence.OperandDAG
