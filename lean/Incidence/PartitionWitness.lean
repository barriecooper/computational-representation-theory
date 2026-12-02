module

public import Incidence.ReciprocalEndpoints
public import Incidence.PartitionSchedule
public import Incidence.BasedWitness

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

variable {X Y : BasedObject.{max u v,v,u} R}

/-- The itinerary executes both reciprocal transports with their pivots and
reciprocals supplied. Representation and preparation are outside this edge's
itinerary. -/
def partitionTransportCharge {p : Partition I G} (o : Orders p)
    (d : I → R) (s : G → R) : Budget
  | .transport, .mul =>
    (o.groups.map fun j => (ReciprocalSchedule.cost
      (ReciprocalSchedule.accumulate (R := R) (o.members j))).2.1).sum +
      ((o.reverseRun d s).map Prod.snd).sum
  | _, _ => 0

omit [Fintype I] [Fintype G] in
theorem partitionTransportCharge_mul {p : Partition I G} (o : Orders p)
    (d : I → R) (s : G → R) :
    partitionTransportCharge o d s .transport .mul = 4 * p.pairs.card := by
  unfold partitionTransportCharge
  rw [o.forwardCost (R := R), o.reverseCost d s]
  change p.pairs.card + 3 * p.pairs.card = 4 * p.pairs.card
  omega

/-- A single checked edge can be used in the joint path filtration. -/
def singleWitnessInterface (f : X ⟶ Y) (b : Budget) : Interface (BasedObject.{max u v,v,u} R) where
  Edge A B := PLift (A = X ∧ B = Y)
  meaning e := by
    obtain ⟨hA, hB⟩ := e.down
    subst hA
    subst hB
    exact f
  charge _ := b

theorem singleWitness_feasible (f : X ⟶ Y) (b : Budget) :
    Feasible (singleWitnessInterface f b) f b := by
  refine ⟨.cons (PLift.up ⟨rfl, rfl⟩) (.nil Y), ?_, ?_⟩
  · simp [Path.meaning, singleWitnessInterface]
  · simp [Path.charge, singleWitnessInterface]

theorem partitionWitness_feasible (p : Partition I G) (o : Orders p) (group : I → G)
    (hI : ∀ i, i ∈ p.pairs) (hG : ∀ j, j ∈ p.groups)
    (hg : ∀ i, group i ∈ p.groups ∧ i ∈ p.members (group i)) (u v : I → R)
    (r : SingletonFiber fun i => determinant (u i) (v i)) :
    let f := partitionWitness p group hI hG hg u v r
    let s := fiberEquiv p group hI hG hg _ r
    let b := partitionTransportCharge o (fun i => determinant (u i) (v i)) s.val
    Feasible (singleWitnessInterface f b) f b := by
  dsimp only
  exact singleWitness_feasible _ _

end Incidence.ReciprocalPartition
