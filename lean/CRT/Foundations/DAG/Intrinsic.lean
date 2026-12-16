module

public import CRT.Foundations.DAG.Syntax
public import CRT.Foundations.DAG.InterfacePaths

/-! # Ordered operand incidence without a termination certificate -/

@[expose] public section

namespace Incidence

/-- Consumer ports name edges, including parallel uses of the same value. -/
structure OperandPorts (V : Type*) where
  arity : V → Nat
  operand (v : V) : Fin (arity v) → V

/-- Output occurrences are additional boundary data. -/
structure RootedPorts (V : Type*) extends OperandPorts V where
  outputCount : Nat
  output : Fin outputCount → V

variable {V : Type*}

namespace OperandPorts

abbrev Edge (P : OperandPorts V) := Σ v, Fin (P.arity v)

/-- The relation suffices for termination but forgets port multiplicity. -/
def Depends (P : OperandPorts V) (u v : V) := ∃ i, P.operand v i = u

/-- Layers need not separate independent vertices. -/
structure Ranking (P : OperandPorts V) where
  bound : Nat
  layer : V → Fin bound
  increasing : ∀ {u v}, P.Depends u v → layer u < layer v

variable (P : OperandPorts V)

/-- A supplied certificate is a constructive termination measure, even on infinite V. -/
theorem Ranking.wf {P : OperandPorts V} (r : P.Ranking) : WellFounded P.Depends :=
  (measure fun v => (r.layer v).val).wf.mono fun _ _ h => r.increasing h

/-- Count strict ancestors. Computation requires an enumeration and a decision
procedure for positive reachability, not just the absence of cycles. -/
def ancestorRanking [Fintype V] [DecidableRel (Relation.TransGen P.Depends)]
    (h : InterfacePaths.Acyclic P.Depends) : P.Ranking where
  bound := Fintype.card V + 1
  layer v := ⟨(Finset.univ.filter fun u => Relation.TransGen P.Depends u v).card,
    Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  increasing := by
    intro u v e
    apply Finset.card_lt_card
    constructor
    · intro x m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp m).2.tail e⟩
    · intro sub
      exact h u (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, Relation.TransGen.single e⟩))).2

/-- The finite existence theorem uses classical enumeration and decisions. -/
theorem acyclic_iff_ranked [Finite V] :
    InterfacePaths.Acyclic P.Depends ↔ Nonempty P.Ranking := by
  classical
  let := Fintype.ofFinite V
  exact ⟨fun h => ⟨P.ancestorRanking h⟩, fun ⟨r⟩ v => r.wf.transGen.irrefl.irrefl v⟩

theorem acyclic_iff_wf [Finite V] :
    InterfacePaths.Acyclic P.Depends ↔ WellFounded P.Depends :=
  ⟨fun h => ((P.acyclic_iff_ranked.mp h).elim fun r => r.wf),
    fun h v => h.transGen.irrefl.irrefl v⟩

end OperandPorts

/-- A finite walk can be recorded even in a cyclic diagram. -/
inductive RootedPorts.Path (P : RootedPorts V) : V → Type _ where
  | root {v} (j : {j // P.output j = v}) : Path P v
  | step {w v} (p : Path P w) (i : {i // P.operand w i = v}) : Path P v

def RootedPorts.Reachable (P : RootedPorts V) (v : V) := Nonempty (P.Path v)

namespace OperandDAG

variable {I S L : Type*} [Fintype V] (D : OperandDAG V I S L)

/-- Forget labels and rank, retaining ordered operand and output occurrences. -/
def ports : RootedPorts V where
  arity v := (D.node v).arity
  operand := D.operand
  outputCount := D.outputCount
  output := D.output

def ranking : D.ports.toOperandPorts.Ranking where
  bound := D.rankBound
  layer := D.rank
  increasing := by
    rintro _ v ⟨i,rfl⟩
    exact D.operand_lt v i

/-- Replace just the termination certificate, keeping labels and boundary fixed. -/
def withRanking (r : D.ports.toOperandPorts.Ranking) : OperandDAG V I S L where
  rankBound := r.bound
  rank := r.layer
  node := D.node
  operand := D.operand
  operand_lt _ i := r.increasing ⟨i, rfl⟩
  outputCount := D.outputCount
  output := D.output

def portEquiv (w v : V) : D.PortAt w v ≃ {i // D.ports.operand w i = v} :=
  Equiv.refl _

def forgetPath {v : V} : D.Path v → D.ports.Path v
  | .root j => .root j
  | .step p i => .step (forgetPath p) i

def restorePath {v : V} : D.ports.Path v → D.Path v
  | .root j => .root j
  | .step p i => .step (restorePath p) i

/-- Preserve each output index and each port along the entire walk. -/
def intrinsicPath (v : V) : D.Path v ≃ D.ports.Path v where
  toFun := D.forgetPath
  invFun := D.restorePath
  left_inv p := by induction p <;> simp_all [forgetPath, restorePath]
  right_inv p := by induction p <;> simp_all [forgetPath, restorePath]

theorem reachable_ports (v : V) : D.Reachable v ↔ D.ports.Reachable v :=
  (D.intrinsicPath v).nonempty_congr

theorem finite_paths (v : V) : Finite (D.ports.Path v) :=
  Finite.of_equiv _ (D.intrinsicPath v)

/-- Retain exactly the decoration needed to distinguish a nullary gate from a leaf. -/
def gateMask (v : V) := (D.node v).isGate

/-- Reachable gates are counted once, regardless of the number of output paths. -/
noncomputable def reachableGateCount :=
  Nat.card {v : V // D.gateMask v = true ∧ D.Reachable v}

/-- Certify a proposed path count by checking only its local recurrence. -/
theorem multiplicity_unique (m : V → Nat)
    (h : ∀ v, m v = Nat.card (D.OutputAt v) +
      ∑ w, Nat.card (D.PortAt w v) * m w) (v : V) :
    D.multiplicity v = m v := by
  rw [multiplicity_recurrence, h v]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : Nonempty (D.PortAt w v)
  · rw [multiplicity_unique m h w]
  · have : IsEmpty (D.PortAt w v) := not_nonempty_iff.mp e
    simp
termination_by D.rankBound - (D.rank v).val
decreasing_by
  obtain ⟨i⟩ := e
  have bound := (D.rank w).isLt
  have edge := D.operand_lt w i.val
  rw [i.property] at edge
  change (D.rank v).val < (D.rank w).val at edge
  omega

variable {D} {E : OperandDAG V I S L}

/-- Transport between arbitrary certificates over the same ordered incidence. -/
def pathsOfPorts (h : D.ports = E.ports) (v : V) : D.Path v ≃ E.Path v :=
  (D.intrinsicPath v).trans ((Equiv.cast (congrArg (fun P : RootedPorts V => P.Path v) h)).trans
    (E.intrinsicPath v).symm)

theorem multiplicity_ports (h : D.ports = E.ports) (v : V) :
    D.multiplicity v = E.multiplicity v :=
  Nat.card_congr (pathsOfPorts h v)

/-- Counts depend only on ordered rooted incidence and which vertices are gates. -/
theorem counts_ports (h : D.ports = E.ports) (g : D.gateMask = E.gateMask) :
    D.storedGateCount = E.storedGateCount ∧
    D.reachableGateCount = E.reachableGateCount ∧
    D.unfoldedGateCount = E.unfoldedGateCount := by
  have reach : D.Reachable = E.Reachable := funext fun v =>
    propext (pathsOfPorts h v).nonempty_congr
  have unfoldCount (A : OperandDAG V I S L) :
      A.unfoldedGateCount =
        Nat.card (Σ v : {v // A.gateMask v = true}, A.ports.Path v.val) :=
    Nat.card_congr (Equiv.sigmaCongrRight fun v : A.Gate => A.intrinsicPath v.val)
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card {v // D.gateMask v = true} = Nat.card {v // E.gateMask v = true}
    rw [g]
  · rw [reachableGateCount, reachableGateCount, g, reach]
  · rw [unfoldCount, unfoldCount, g, h]

end OperandDAG

namespace RootedPorts

variable (P : RootedPorts V)

/-- A section of the forgetful map on ranked incidence. The uniform dummy
label makes every vertex a gate, so this section is for paths only. -/
def asRanked [Fintype V] (r : P.toOperandPorts.Ranking) :
    OperandDAG V Empty Empty Unit where
  rankBound := r.bound
  rank := r.layer
  node v := .gate () (P.arity v)
  operand := P.operand
  operand_lt _ i := r.increasing ⟨i, rfl⟩
  outputCount := P.outputCount
  output := P.output

theorem ports_asRanked [Fintype V] (r : P.toOperandPorts.Ranking) :
    (P.asRanked r).ports = P := rfl

/-- Recover path finiteness without a chosen ranking, enumeration or gate
decoration in the statement. The ranked proof is reused by transport. -/
theorem finitePath [Finite V] (h : InterfacePaths.Acyclic P.toOperandPorts.Depends)
    (v : V) : Finite (P.Path v) := by
  let := Fintype.ofFinite V
  obtain ⟨r⟩ := P.toOperandPorts.acyclic_iff_ranked.mp h
  exact (P.asRanked r).finite_paths v

end RootedPorts
end Incidence
