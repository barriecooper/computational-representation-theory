module

public import CRT.Representations.Feedback.FiniteOrbit

/-!
# Executable minimum storage sections
Coverage by the chosen owner makes every output lookup total. Running
intersection is required for the actual scanned links.

Start with Market and purchase. The caller supplies Valid to justify the traversal,
projection and owner coverage. Use purchased for the returned function and its storage
optimum, or refused to exclude all permitted sections.
-/

@[expose] public section
namespace Incidence.ChargedRunner
open Join
variable {I S T L O C : Type} [DecidableEq I]  [Fintype S]
  [DecidableEq S] [Fintype L] [Fintype T] [DecidableEq T] [AddMonoid C]

/-- Data for one storage problem. Candidate lists constrain root representatives,
while the state list supports endpoint lookup. Structural assumptions are collected
separately in Valid. -/
structure Market (I S T : Type) where
  /-- Map concrete representatives to base states. -/
  project : S → T
  /-- Test every concrete endpoint, including the starting pin. -/
  eligible : S → Bool
  /-- Base start associated with each bag label. -/
  roots : I → T
  /-- Permitted concrete starts before projection, eligibility and coherence filtering.
  -/
  candidates : I → List S
  /-- Concrete lookup order. Valid requires coverage of the entire carrier. -/
  states : List S
  /-- Choose one containing region per base state for billing and decoding. -/
  owner : T → I
  /-- Storage price of a concrete representative, independent of transition charges. -/
  weight : S → ℕ

variable (P : ChargedRunner S L O C) (M : Market I S T)

/-- Filter declared starts to local pins, test complete overlap agreement and charge
each row only for states it owns. Orbit computations can recur during comparisons and
pricing. -/
def table : Input I S where
  rows i := (M.candidates i).filter fun x =>
    decide (M.project x = M.roots i ∧ ∀ u ∈ P.reach x, M.eligible u = true) &&
      P.compatible M.project x x
  test _ _ := P.compatible M.project
  price i x := ∑ t : T, if M.owner t = i then
    M.weight (P.lookup M.project M.states x t) else 0

/-- Read the selected start at the owner and look up the requested endpoint. For legal
traces under Valid, faithful identifies this function with the pinned section. -/
def decode (x : I → S) (t : T) :=
  P.lookup M.project M.states (x (M.owner t)) t

/-- Compute an optional representative function and storage bill. The algorithm
consumes data alone. Apply purchased or refused with the structural certificate to
interpret the result. -/
def purchase (s : Shape I) :=
  (solve (P.table M) s).map fun p => (P.decode M p.pick,p.bill)

variable {P M} {Q : ChargedRunner T L O C} {s : Shape I}

/-- Caller-supplied guarantees for purchase. In particular, running intersection must
hold on the scanned links. A tree proof using extra available links alone does not
suffice. -/
structure Valid (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (s : Shape I) : Prop where
  /-- Exact projection preserving observations, rejection, charges and successor
  projections. -/
  hom : P.Hom Q M.project
  /-- Every concrete endpoint is available for lookup. -/
  full : ∀ u, u ∈ M.states
  /-- The assigned owner reaches the state it must represent. This supplies coverage. -/
  own : ∀ t, t ∈ Q.orbit (M.roots (M.owner t))
  /-- Distinct traversal labels prevent conflicting trace entries and duplicate prices.
  -/
  unique : distinct s
  /-- Every declared root participates in the optimisation. -/
  allNodes : ∀ i, i ∈ nodes s
  /-- The base orbits admit a running-intersection construction using the traversal
  links. -/
  running : Tables.Tree (fun i => Q.orbit (M.roots i)) (edge s) Set.univ

/-- Eligible charged section whose representative at each root belongs to that label’s
original candidate list. Unlisted starts are outside the comparison class. -/
def Allowed (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (g : T → S) :=
  P.Section Q M.project (fun u => M.eligible u = true) g ∧
    ∀ i, g (M.roots i) ∈ M.candidates i

omit [AddMonoid C] in
/-- When all labels participate, summing owner tariffs gives exactly the decoded bill
once per base state. This identity alone gives no section guarantee. -/
theorem accounting (P : ChargedRunner S L O C) (M : Market I S T)
    (s : Shape I) (all : ∀ i, i ∈ nodes s) (x : I → S) :
    cost (P.table M) s x = ∑ t, M.weight (P.decode M x t) := by
  unfold cost
  simp only [table]
  rw [Finset.sum_comm]
  simp [all,decode]

variable (v : Valid P Q M s)
include v

omit [Fintype T] in
/-- Under Valid, lookup reproduces any permitted section with these pins pointwise.
Forced endpoints remove the apparent freedom in selecting an owner or lookup order. -/
theorem faithful (x : I → S) (g : T → S) (h : Allowed P Q M g)
    (pin : ∀ i, g (M.roots i) = x i) : P.decode M x = g := by
  funext t
  let i := M.owner t
  have p : M.project (x i) = M.roots i := by rw [← pin]; exact h.1.1 _
  obtain ⟨u,m,e⟩ := (v.hom.region (x i) t).mp (by rw [p]; exact v.own t)
  have k (z) (mz : z ∈ P.orbit (x i)) : g (M.project z) = z :=
    h.1.forced (p.symm ▸ pin i) mz
  have a : P.CompatibleStarts M.project (x i) (x i) :=
    fun z mz w mw eq => (k z mz).symm.trans ((congrArg g eq).trans (k w mw))
  exact (P.lookup_eq M.project _ _ _ _ (v.full u) m e a).trans
    ((k u m).symm.trans (congrArg g e))

/-- Under Valid, legal assignments are exactly the root restrictions of permitted
sections. Tree propagation promotes local overlap tests to global agreement. -/
theorem bridge (x : I → S) :
    legal (P.table M) s x ↔ ∃ g, Allowed P Q M g ∧ ∀ i, g (M.roots i) = x i := by
  have cover : Q.Covers M.roots := fun t => ⟨_,v.own t⟩
  have row (i) : x i ∈ (P.table M).rows i ↔
      x i ∈ M.candidates i ∧ P.LocalPin M.project (fun u => M.eligible u = true)
        (M.roots i) (x i) := by
    simp [table,LocalPin,compatible_iff,reach_iff,and_assoc]
  constructor
  · intro h
    have m (i) := (row i).mp (h.1 i (v.allNodes i))
    obtain ⟨g,a,p⟩ := (treePins v.hom cover v.running x (fun i => (m i).2)).mpr
      (fun i j e => (P.compatible_iff _ _ _).mp (h.2 i j e))
    exact ⟨g,⟨a,fun i => by rw [p]; exact (m i).1⟩,p⟩
  · rintro ⟨g,⟨a,b⟩,p⟩
    have f (i) : M.project (x i) = M.roots i := by rw [← p]; exact a.1 _
    have k (i z) (m : z ∈ P.orbit (x i)) : g (M.project z) = z :=
      a.forced (by rw [f,p]) m
    have c (i j) : P.CompatibleStarts M.project (x i) (x j) :=
      fun z mz w mw eq => (k i z mz).symm.trans ((congrArg g eq).trans (k j w mw))
    refine ⟨fun i _ => (row i).mpr ⟨by rw [← p]; exact b i,f i,?_,c i i⟩,
      fun i j _ => (P.compatible_iff _ _ _).mpr (c i j)⟩
    intro z m
    rw [← k i z m]
    exact a.2.1 _

/-- Under Valid, the actual returned function satisfies the charged section law and
declared domains. Its bill counts each base state once and is minimal among all
permitted sections. -/
theorem purchased {g : T → S} {n : ℕ} (e : P.purchase M s = some (g,n)) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ a, Allowed P Q M a → n ≤ ∑ t, M.weight (a t) := by
  obtain ⟨p,h,k⟩ := Option.map_eq_some_iff.mp e
  cases k
  obtain ⟨b,c,d⟩ := optimum _ _ v.unique h
  obtain ⟨a,u,w⟩ := (bridge v _).mp b
  rw [faithful v _ _ u w]
  refine ⟨u,c.trans ?_,fun z hz => ?_⟩
  · rw [accounting P M s v.allNodes,faithful v _ _ u w]
  · let x := fun i => z (M.roots i)
    have k := d x ((bridge v x).mpr ⟨z,hz,fun _ => rfl⟩)
    rwa [accounting P M s v.allNodes,faithful v x z hz (fun _ => rfl)] at k

/-- Under Valid, failure is equivalent to absence of a section respecting eligibility
and the supplied candidate lists. Enlarging those lists can change the answer. -/
theorem refused : P.purchase M s = none ↔ ¬ ∃ g, Allowed P Q M g := by
  rw [purchase,Option.map_eq_none_iff,failure _ _ v.unique]
  apply not_congr
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨g,k,_⟩ := (bridge v x).mp h
    exact ⟨g,k⟩
  · rintro ⟨g,h⟩
    exact ⟨_,(bridge v _).mpr ⟨g,h,fun _ => rfl⟩⟩

omit v [Fintype S] [Fintype L] [DecidableEq I] [DecidableEq T] [AddMonoid C] in
/-- The section law makes representatives injective, so summing over the concrete
image counts precisely the same storage weight as summing over base states. -/
theorem image_bill (g : T → S) (h : Allowed P Q M g) :
    ∑ u ∈ Finset.univ.image g, M.weight u = ∑ t, M.weight (g t) :=
  Finset.sum_image (Function.LeftInverse.injective h.1.1).injOn

end Incidence.ChargedRunner
