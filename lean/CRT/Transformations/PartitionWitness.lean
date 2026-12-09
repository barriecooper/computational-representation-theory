module

public import CRT.Transformations.Reciprocal.Endpoints
public import CRT.Transformations.PartitionSchedule
public import CRT.Representations.Sections.BasedWitness

@[expose] public section

namespace Incidence.ReciprocalPartition

open CategoryTheory PresentationContraction WitnessBudget

universe u v
variable {I G : Type u} {R : Type v} [DecidableEq I] [DecidableEq G] [CommRing R]

def SingletonFiber (d : I → R) := {r : I → R // ∀ i, d i * r i = 1}

def GroupedFiber (p : Partition I G) (d : I → R) :=
  {s : G → R // ∀ j, product (p.members j) d * s j = 1}

/-- These are the two reciprocal fibres over the same retained pair
coordinates. Coverage is stated on the actual basis types. -/
def fiberEquiv (p : Partition I G) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (d : I → R) :
    SingletonFiber d ≃ GroupedFiber p d where
  toFun r := ⟨fun j => forward (p.members j) r.val, fun j => by
    apply sub_eq_zero.mp
    change residual _ _ = 0
    rw [forward_residual]
    have hp : product (p.members j) (fun i => 1 + residual (d i) (r.val i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [residual, r.property i]
    rw [hp, sub_self]⟩
  invFun s := ⟨fun i => reverse (p.members (group i)) d (s.val (group i)) i, fun i => by
    apply sub_eq_zero.mp
    change residual _ _ = 0
    rw [reverse_residual _ _ _ (hg i).2, residual, s.property, sub_self]⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    exact p.reverse_forward group (fun i _ => hg i) d r.val (fun k _ => r.property k) (hI i)
  right_inv s := by
    apply Subtype.ext
    funext j
    exact p.forward_reverse group (fun i _ => hg i) d s.val (hG j) (s.property j)

/-- Ordered outputs realize both semantic directions on the whole fibre.
The group and member labels are the supplied enumerations. -/
theorem fiberEquiv_runs (p : Partition I G) (o : Orders p) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (d : I → R)
    (r : SingletonFiber d) (s : GroupedFiber p d) :
    let e := fiberEquiv p group hI hG hg d
    o.forwardRun r.val = o.groups.map (fun j => some ((e r).val j)) ∧
      o.reverseRun d s.val =
        o.groups.map (fun j => some ((o.members j).map (e.symm s).val)) := by
  constructor
  · exact o.forwardRun_eq r.val
  · rw [o.reverseRun_eq]
    apply List.map_congr_left
    intro j _
    congr 1
    apply List.map_congr_left
    intro i hi
    have hm : i ∈ p.members j := by
      rw [← o.members_set]
      exact List.mem_toFinset.mpr hi
    have he := p.selected_group group (fun k _ => hg k) (hG j) hm
    change reverse (p.members j) d (s.val j) i =
      reverse (p.members (group i)) d (s.val (group i)) i
    rw [he]

variable [Fintype I] [Fintype G]

def singletonObject (u v : I → R)
    (r : SingletonFiber fun i => determinant (u i) (v i)) : BasedObject.{max u v,v,u} R where
  State := SingletonFiber fun i => determinant (u i) (v i)
  point := r
  Basis := Fin 2 × I ⊕ I
  finiteBasis := inferInstance
  decidableBasis := inferInstance
  differential := graphJacobian (pairJacobian u v) (graphGradient (fun i => {i}) u v r.val)
    (fun i => determinant (u i) (v i))

def groupedObject (p : Partition I G) (u v : I → R)
    (s : GroupedFiber p fun i => determinant (u i) (v i)) : BasedObject.{max u v,v,u} R where
  State := GroupedFiber p fun i => determinant (u i) (v i)
  point := s
  Basis := Fin 2 × I ⊕ G
  finiteBasis := inferInstance
  decidableBasis := inferInstance
  differential := graphJacobian (pairJacobian u v) (graphGradient p.members u v s.val)
    (fun j => product (p.members j) fun i => determinant (u i) (v i))

/-- The fixed-fibre comparison packages the polynomial semantic maps and
the evaluated two-term comparison at the corresponding points. -/
def partitionWitness (p : Partition I G) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (u v : I → R)
    (r : SingletonFiber fun i => determinant (u i) (v i)) :
    BasedWitness (singletonObject u v r)
      (groupedObject p u v (fiberEquiv p group hI hG hg _ r)) where
  semantic := fiberEquiv p group hI hG hg _
  preservesPoint := rfl
  evaluated :=
    endpointComparison p.members u v r.val _ r.property
      (fiberEquiv p group hI hG hg _ r).property

open ReciprocalSchedule (cost accumulate productCode)

/-- Sum the instruction counts of the forward and reverse programs, with
determinants and the corresponding source reciprocals supplied for each
direction. The other ledgers have no scheduled tasks on this edge. -/
def partitionTransportCharge {p : Partition I G} (o : Orders p) : Budget
  | .transport, operation =>
    let component : ℕ × ℕ × ℕ → ℕ := match operation with
      | .addSub => Prod.fst
      | .mul => fun c => c.2.1
      | .inv => fun c => c.2.2
    (o.groups.map fun j => component (cost (accumulate (R := R) (o.members j))) +
      component (cost (productCode (R := R) .complement 0 (o.members j).length))).sum
  | _, _ => 0

omit [Fintype I] [Fintype G] [CommRing R] in
theorem partitionTransportCharge_mul {p : Partition I G} (o : Orders p) :
    partitionTransportCharge (R := R) o .transport .mul = 4 * p.pairs.card := by
  change (o.groups.map fun j => (cost (accumulate (R := R) (o.members j))).2.1 +
    (cost (productCode (R := R) .complement 0 (o.members j).length)).2.1).sum = _
  rw [List.sum_map_add, o.forwardCost (R := R), o.reverseCost (R := R)]
  omega

omit [Fintype I] [Fintype G] [CommRing R] in
theorem partitionTransportCharge_eq {p : Partition I G} (o : Orders p)
    (ledger : Ledger) (operation : Operation) :
    partitionTransportCharge (R := R) o ledger operation =
      match ledger, operation with
      | .transport, .mul => 4 * p.pairs.card
      | _, _ => 0 := by
  cases ledger <;> cases operation
  all_goals first
    | exact partitionTransportCharge_mul (R := R) o
    | simp [partitionTransportCharge, ReciprocalSchedule.cost_accumulate,
        ReciprocalSchedule.productCode_cost]

/-- This edge's budget realizes reciprocal reconstruction. The evaluated
chain maps and homotopies are retained as mathematical witnesses, with
their execution outside this itinerary. -/
def partitionReconstructionInterface (p : Partition I G) (o : Orders p) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (u v : I → R)
    (r : SingletonFiber fun i => determinant (u i) (v i)) :
    Interface (BasedObject.{max u v,v,u} R) where
  Edge X Y := PLift (X = singletonObject u v r ∧
    Y = groupedObject p u v (fiberEquiv p group hI hG hg _ r))
  meaning e := by
    obtain ⟨hX, hY⟩ := e.down
    subst hX
    subst hY
    exact partitionWitness p group hI hG hg u v r
  charge _ := partitionTransportCharge (R := R) o

theorem partitionWitness_feasible (p : Partition I G) (o : Orders p) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (u v : I → R)
    (r : SingletonFiber fun i => determinant (u i) (v i)) :
    let d := fun i => determinant (u i) (v i)
    let f := partitionWitness p group hI hG hg u v r
    let W := partitionReconstructionInterface p o group hI hG hg u v r
    Feasible W f (partitionTransportCharge (R := R) o) ∧
      ∀ (a : SingletonFiber d) (b : GroupedFiber p d),
        o.forwardRun a.val = o.groups.map (fun j => some ((f.semantic a).val j)) ∧
        o.reverseRun d b.val =
          o.groups.map (fun j => some ((o.members j).map (f.semantic.symm b).val)) := by
  dsimp only
  constructor
  · refine ⟨.cons (PLift.up ⟨rfl, rfl⟩) (.nil _), ?_, ?_⟩
    · simp [Path.meaning, partitionReconstructionInterface]
    · simp [Path.charge, partitionReconstructionInterface]
  · intro a b
    exact fiberEquiv_runs p o group hI hG hg _ a b

end Incidence.ReciprocalPartition
