module

public import CRT.Representations.Feedback.FibreSupport

/-!
# Reusing cached optimisation on a support

Use Sparse.feasible before choosing a layout. Sparse.bought and
Sparse.declined apply to the original buy, with exactly the same market.
-/

@[expose] public section
namespace Incidence.ChargedRunner.Cache
open Bags
variable {I B S T L O C : Type} [AddMonoid C]
  {P : ChargedRunner S L O C} {Q : ChargedRunner T L O C}
  {M : Market I S T} {ids : List I} {links : I → I → Bool}

/-- The ordinary cache prerequisites with only induced connectivity
required of the scanned graph. -/
structure Sparse (P : ChargedRunner S L O C) (Q : ChargedRunner T L O C)
    (M : Market I S T) (ids : List I) (links : I → I → Bool) : Prop where
  /-- Complete graph safety packages projection, lookup, enumeration and ownership. -/
  base : Safe P Q M ids (fun _ _ => true)
  /-- Every shared endpoint has its own connected support. -/
  support : Q.Support M.roots links

/-- The former dense hypothesis suffices, including for repeated roots. -/
theorem Safe.sparse (a : Safe P Q M ids links) : Sparse P Q M ids links := by
  refine ⟨⟨a.hom,a.full,a.listed,a.own,fun _ _ _ _ _ => .inr rfl⟩,?_⟩
  intro t c h i j u v
  rcases a.overlap i j t u v with rfl|e
  · rfl
  exact h i j e u v

namespace Sparse
variable [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype L] [Fintype T]
  [DecidableEq T] (a : Sparse P Q M ids links)
include a

/-- Equality of the feasible predicates holds before minimising and
without any decomposition. The complete graph is only a proof device. -/
theorem feasible (x : I → Row S) :
    Feasible (problem P M ids links) x ↔
    Feasible (problem P M ids (fun _ _ => true)) x := by
  constructor
  · intro h
    have m (i) : x i = prepare P M (x i).1 ∧ (x i).1 ∈ M.candidates i ∧
        P.LocalPin M.project (fun z => M.eligible z = true) (M.roots i) (x i).1 := by
      have u : x i ∈ fetch (bank P M ids) i := h.1 i
      rwa [fetch_bank P M ids i (a.base.listed i),local_iff P M a.base.full] at u
    have k (i j) : agree M (x i) (x j) = true ↔
        P.CompatibleStarts M.project (x i).1 (x j).1 := by
      conv => lhs; lhs; rw [(m i).1,(m j).1]
      exact agreement P M a.base.full _ _
    exact ⟨h.1,fun i j _ => (k i j).mpr (propagatePins a.support a.base.hom
      (fun l => (x l).1) (fun l => (m l).2.2.1) (fun l => (m l).2.2.2.2)
      (fun u v e => (k u v).mp (h.2 u v e)) i j)⟩
  · exact fun h => ⟨h.1,fun i j _ => h.2 i j rfl⟩

variable [Fintype I] [DecidableEq B] [Inhabited S] {l : Layout I B} {w : ℕ}
  (v : Bags.Valid (problem P M ids links) l w)
include v
/-- Exact storage minimum over original eligible charged sections. -/
theorem bought {g : T → S} {n : ℕ} (e : buy P M ids links l = some (g,n)) :
    Allowed P Q M g ∧ n = ∑ t, M.weight (g t) ∧
      ∀ z, Allowed P Q M z → n ≤ ∑ t, M.weight (z t) := by
  obtain ⟨⟨x,m⟩,u,k⟩ := Option.map_eq_some_iff.mp e
  cases k
  obtain ⟨h,b,d⟩ := optimal v u
  refine ⟨realise a.base _ ((feasible a _).mp h),b.trans (tariff _ _ _ _ _),?_⟩
  intro z hz
  obtain ⟨y,r,t⟩ := encode a.base z hz
  simpa only [tariff,t] using d y ((feasible a y).mpr r)

omit [Fintype I] in
/-- Refusal is complete relative to the original permitted starts. -/
theorem declined : buy P M ids links l = none ↔ ¬ ∃ g, Allowed P Q M g := by
  rw [buy,Option.map_eq_none_iff,impossible v]
  exact not_congr ⟨fun ⟨x,h⟩ => ⟨_,realise a.base x ((feasible a x).mp h)⟩,fun ⟨g,h⟩ => by
    obtain ⟨y,r,_⟩ := encode a.base g h
    exact ⟨_,(feasible a _).mpr r⟩⟩

/-- Changing the support, state payer and valid bag layout preserves
the optional optimum, even if different tied representatives are selected. -/
theorem samePrice {B' : Type} [DecidableEq B'] (payer : T → I)
    (other : I → I → Bool) (a' : Sparse P Q { M with owner := payer } ids other)
    {l' : Layout I B'} {w' : ℕ}
    (v' : Bags.Valid (problem P { M with owner := payer } ids other) l' w') :
    (buy P M ids links l).map Prod.snd =
      (buy P { M with owner := payer } ids other l').map Prod.snd := by
  cases e : buy P M ids links l with
  | none =>
    have f := (declined a' v').mpr ((declined a v).mp e)
    rw [f]
  | some z =>
    obtain ⟨g,m⟩ := z
    obtain ⟨h,c,d⟩ := bought a v e
    cases f : buy P { M with owner := payer } ids other l' with
    | none => exact ((declined a' v').mp f ⟨g,h⟩).elim
    | some y =>
      obtain ⟨u,n⟩ := y
      obtain ⟨k,b,r⟩ := bought a' v' f
      exact congrArg some (Nat.le_antisymm ((d u k).trans b.ge) ((r g h).trans c.ge))

end Sparse
end Incidence.ChargedRunner.Cache
