module

public import CRT.Representations.Feedback.PinCache

/-!
# Cheapest charged sections on decomposed interaction graphs

Use `Safe` for overlap coverage, independently of the bag certificate.
The executable `buy` returns a representative function. The comparison
class is the original market, including eligibility and candidate lists.
-/

@[expose] public section
namespace Incidence.ChargedRunner.Cache
open Bags
variable {I B S T L O C : Type} [AddMonoid C]
  {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {M : Market I S T} {ids : List I} {links : I → I → Bool}

/-- Input guarantees independent of decomposition. Extra interactions are safe. -/
structure Safe (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (ids : List I) (links : I → I → Bool) : Prop where
  /-- Exact projection including rejected letters and charges. -/
  hom : P.Hom Q M.project
  /-- Lookup enumeration covers all concrete states. -/
  full : ∀ u, u ∈ M.states
  /-- Every root has an entry in the cache. -/
  listed : ∀ i, i ∈ ids
  /-- Every assigned root reaches the state it pays for. -/
  own : ∀ t, t ∈ Q.orbit (M.roots (M.owner t))
  /-- Include both orientations of every distinct overlapping pair. -/
  overlap : ∀ i j t, t ∈ Q.orbit (M.roots i) → t ∈ Q.orbit (M.roots j) →
    i = j ∨ links i j = true

variable [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype L] [Fintype T]
  [DecidableEq T] (a : Safe P Q M ids links)
include a

private theorem rows (i : I) (u : Row S) :
    u ∈ (problem P M ids links).domain i ↔ u = prepare P M u.1 ∧
      u.1 ∈ M.candidates i ∧ P.LocalPin M.project (fun z => M.eligible z = true)
        (M.roots i) u.1 := by
  change u ∈ fetch (bank P M ids) i ↔ _
  rw [fetch_bank P M ids i (a.listed i),local_iff P M a.full]

omit [DecidableEq I] [Fintype T] in
/-- All forced endpoints, including the owned ones, are read correctly. -/
theorem recover (x : I → Row S) (g : T → S) (h : Allowed P Q M g)
    (pin : ∀ i, g (M.roots i) = (x i).1)
    (ready : ∀ i, x i = prepare P M (x i).1) : readback M x = g := by
  funext t
  let i := M.owner t
  have p : M.project (x i).1 = M.roots i := by rw [← pin]; exact h.1.1 _
  obtain ⟨u,m,e⟩ := (a.hom.region (x i).1 t).mp (by rw [p]; exact a.own t)
  have k (z) (mz : z ∈ P.orbit (x i).1) : g (M.project z) = z :=
    h.1.forced (by rw [p,pin]) mz
  have c : P.CompatibleStarts M.project (x i).1 (x i).1 :=
    fun z mz w mw eq => (k z mz).symm.trans ((congrArg g eq).trans (k w mw))
  change get M (x i) t = g t
  rw [ready i,get_prepare]
  exact (P.lookup_eq M.project _ _ _ _ (a.full u) m e c).trans
    ((k u m).symm.trans (congrArg g e))

/-- Local agreement on covered interactions suffices for a genuine section. -/
theorem realise (x : I → Row S) (h : Feasible (problem P M ids links) x) :
    Allowed P Q M (readback M x) := by
  have m i := (rows a i _).mp (h.1 i)
  let y := fun i => (x i).1
  have p : P.Picks M.project (fun z => M.eligible z = true) M.roots y :=
    fun i => ⟨(m i).2.2.1,(m i).2.2.2.1⟩
  have c (i j) : P.CompatibleStarts M.project (y i) (y j) := by
    intro u r z s e
    have b (k v) (d : v ∈ P.orbit (y k)) : M.project v ∈ Q.orbit (M.roots k) := by
      rw [← (p k).1]
      exact (a.hom.region _ _).mpr ⟨v,d,rfl⟩
    rcases a.overlap i j (M.project u) (b i u r) (e.symm ▸ b j z s) with eq|link
    · subst j; exact (m i).2.2.2.2 _ r _ s e
    have f : agree M (x i) (x j) = true := h.2 i j link
    rw [(m i).1,(m j).1] at f
    exact (agreement P M a.full _ _).mp f _ r _ s e
  obtain ⟨g,d,k⟩ := (pinnedFamily a.hom (fun t => ⟨_,a.own t⟩) p).mpr
    (bundle_injective.mpr c)
  have ag : Allowed P Q M g := ⟨d,fun i => by rw [k]; exact (m i).2.1⟩
  rwa [recover a x g ag k (fun i => (m i).1)]

/-- Every original permitted section has a feasible cached encoding. -/
theorem encode (g : T → S) (h : Allowed P Q M g) :
    ∃ x, Feasible (problem P M ids links) x ∧ readback M x = g := by
  let y := fun i => g (M.roots i)
  let x := fun i => prepare P M (y i)
  have p : P.Picks M.project (fun z => M.eligible z = true) M.roots y := by
    intro i
    refine ⟨h.1.1 _,?_⟩
    intro z r
    have e : g (M.project z) = z := h.1.forced (by rw [show M.project (y i) = _ from h.1.1 _]) r
    rw [← e]; exact h.1.2.1 _
  have c := bundle_injective.mp ((pinnedFamily a.hom (fun t => ⟨_,a.own t⟩) p).mp
    ⟨g,h.1,fun _ => rfl⟩)
  refine ⟨x,⟨fun i => (rows a i _).mpr ⟨rfl,h.2 i,(p i).1,(p i).2,c i i⟩,?_⟩,
    recover a x g h (fun _ => rfl) (fun _ => rfl)⟩
  exact fun i j _ => (agreement P M a.full _ _).mpr (c i j)

variable [Fintype I] [DecidableEq B] [Inhabited S] {l : Layout I B} {w : ℕ}

omit a [AddMonoid C] [DecidableEq B] [Inhabited S] in
/-- Exactly one root pays per state, independently of the bag owners. -/
theorem tariff (P : ChargedRunner S L O C) (M : Market I S T) (ids : List I)
    (links : I → I → Bool) (x : I → Row S) :
    bill (problem P M ids links) x = ∑ t, M.weight (readback M x t) := by
  simp only [bill,problem]
  rw [Finset.sum_comm]
  simp [readback]

/-- Compute the cache, solve the supplied layout and return the section and bill. -/
def buy (P : ChargedRunner S L O C) (M : Market I S T) (ids : List I)
    (links : I → I → Bool) (l : Layout I B) :=
  (minimise (problem P M ids links) l).map fun z => (readback M z.1,z.2)

variable (v : Bags.Valid (problem P M ids links) l w)
include v

/-- Exact storage minimum over original eligible charged sections. -/
theorem bought {g : T → S} {n : ℕ} (e : buy P M ids links l = some (g,n)) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ z, Allowed P Q M z → n ≤ ∑ t, M.weight (z t) := by
  obtain ⟨⟨x,m⟩,u,k⟩ := Option.map_eq_some_iff.mp e
  cases k
  obtain ⟨h,b,d⟩ := optimal v u
  refine ⟨realise a _ h,b.trans (tariff _ _ _ _ _),?_⟩
  intro z hz
  obtain ⟨y,r,t⟩ := encode a z hz
  simpa only [tariff,t] using d y r

omit [Fintype I] in
/-- Refusal is complete relative to the original permitted starts. -/
theorem declined : buy P M ids links l = none ↔ ¬ ∃ g, Allowed P Q M g := by
  rw [buy,Option.map_eq_none_iff,impossible v]
  exact not_congr ⟨fun ⟨x,h⟩ => ⟨_,realise a x h⟩,fun ⟨g,h⟩ => by
    obtain ⟨y,r,_⟩ := encode a g h
    exact ⟨_,r⟩⟩

/-- Changing the state payer and the entire valid bag layout preserves
the optional optimum, even if different tied representatives are selected. -/
theorem samePrice {B' : Type} [DecidableEq B'] (payer : T → I)
    (a' : Safe P Q { M with owner := payer } ids links)
    {l' : Layout I B'} {w' : ℕ}
    (v' : Bags.Valid (problem P { M with owner := payer } ids links) l' w') :
    (buy P M ids links l).map Prod.snd =
      (buy P { M with owner := payer } ids links l').map Prod.snd := by
  cases e : buy P M ids links l with
  | none =>
    have f := (declined a' v').mpr ((declined a v).mp e)
    rw [f]
  | some z =>
    obtain ⟨g,m⟩ := z
    obtain ⟨h,c,d⟩ := bought a v e
    cases f : buy P { M with owner := payer } ids links l' with
    | none => exact ((declined a' v').mp f ⟨g,h⟩).elim
    | some y =>
      obtain ⟨u,n⟩ := y
      obtain ⟨k,b,r⟩ := bought a' v' f
      exact congrArg some (Nat.le_antisymm ((d u k).trans b.ge) ((r g h).trans c.ge))

end Incidence.ChargedRunner.Cache
