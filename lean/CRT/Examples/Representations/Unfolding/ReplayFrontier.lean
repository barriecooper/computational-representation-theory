module

public import CRT.Examples.Representations.Unfolding.ReplayChecks
public import CRT.Execution.Observers.ReplayBounds
public import CRT.Execution.Observers.ReplaySearch

/-! # Bellman lower certificates for the complete work and storage frontier

Import this module for the six-vertex network or the star family.
For inequalities on a supplied plan alone, import
`CRT.Execution.Observers.ReplayBounds`. Its `first_use` and `volume`
remain available here together with the search interface.
-/

@[expose] public section

namespace Incidence.ReplayChecks
open RootedPorts RootedPorts.Replay

/-- Values available at an instruction boundary in the six-vertex example. -/
abbrev State := Finset (Fin 6)

/-- Indicator for a vertex absent from the current bank. -/
def missing (a : State) (i : Fin 6) := if i ∈ a then 0 else 1

/-- With three slots the join evicts source zero. Pay for a late
source even when the early one is currently present. -/
def remaining (tight : Bool) (a : State) :=
  if 5 ∈ a then 0 else if 4 ∈ a then 1 + missing a 0 else
    2 + (if tight then 1 else missing a 0) + missing a 2 + missing a 3 +
      if 2 ∈ a ∧ 3 ∈ a then 0 else
        if 1 ∈ a then 0 else 1 + if tight then missing a 0 else 0

/-- Deleting values cannot decrease the remaining-work lower bound. -/
theorem anti (tight : Bool) {a c : State} (h : c ⊆ a) :
    remaining tight a ≤ remaining tight c := by
  have h0 := @h 0
  have h1 := @h 1
  have h2 := @h 2
  have h3 := @h 3
  have h4 := @h 4
  have h5 := @h 5
  have m (i) : missing a i ≤ missing c i := by unfold missing; have := @h i; grind
  have l : missing a 0 ≤ 1 := by unfold missing; grind
  unfold remaining
  have := m 0
  have := m 2
  have := m 3
  grind (splits := 18)

/-- One instruction can reduce the certificate by at most one.
The tight certificate needs the three-slot limit at allocation.
The other certificate works with any amount of storage. -/
theorem local_bound (tight : Bool) (a c : State) (v : Fin 6)
    (ok : allowed net Finset.univ a v c = true)
    (bound : tight = true → a.card+1 ≤ 3) :
    remaining tight a ≤ remaining tight c + 1 := by
  obtain ⟨_,fresh,parents,sub,_⟩ := of_decide_eq_true ok
  apply le_trans _ (Nat.add_le_add_right (anti tight sub) 1)
  match v with
  | 0 => simp [remaining,missing,fresh]; grind
  | 1 =>
    have e : 0 ∈ a := parents ⟨0,by decide⟩
    simp [remaining,missing,fresh,e]; grind
  | 2 =>
    have e : 1 ∈ a := parents ⟨0,by decide⟩
    simp [remaining,missing,fresh,e]; grind
  | 3 =>
    have e : 1 ∈ a := parents ⟨0,by decide⟩
    simp [remaining,missing,fresh,e]; grind
  | 4 =>
    have e : 2 ∈ a := parents ⟨0,by decide⟩
    have f : 3 ∈ a := parents ⟨1,by decide⟩
    have k (ht : tight = true) : 0 ∉ a := by
      intro h
      have l : ({0,2,3} : State) ⊆ a := by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> assumption
      have d := Finset.card_le_card l
      rw [show ({0,2,3} : State).card = 3 by decide] at d
      have := bound ht
      omega
    simp [remaining,missing,fresh,e,f]; grind
  | 5 =>
    have e : 4 ∈ a := parents ⟨0,by decide⟩
    have f : 0 ∈ a := parents ⟨1,by decide⟩
    simp [remaining,missing,fresh,e,f]

/-- Sum the one-step estimates along a valid plan ending with vertex 5.
The certificate vanishes at that final bank. The starting bank need
not be empty, so this also bounds the cost of completing a prefix. -/
theorem lower (tight : Bool) (a : State) (u : Plan (Fin 6))
    (h : valid net Finset.univ a u {5} = true)
    (bound : tight = true → high a u ≤ 3) : remaining tight a ≤ u.length := by
  induction u generalizing a with
  | nil =>
    simp [valid] at h
    subst a
    decide +revert
  | cons x xs ih =>
    obtain ⟨v,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    simp only [high,max_le_iff] at bound
    exact (local_bound tight a c v h.1 (fun e => (bound e).1)).trans
      (Nat.add_le_add_right (ih c h.2 (fun e => (bound e).2)) _)

end Incidence.ReplayChecks

namespace Incidence.RootedPorts.Replay

/-! ## When does counting parents suffice?

The general bounds formerly here are now in
`CRT.Execution.Observers.ReplayBounds`. Use `first_use` for the
parents present just before a new value is computed and `volume`
for the size of the final bank. Both remain in this namespace.

For the star, the first bound already accounts for every source
and the join. Loading all sources first realizes equality. For the
six-vertex example, first use alone misses the cost of reloading
source zero. This is why the proof of `frontier` also uses `lower`.
-/

/-- All sources feed a single join. Two output positions request the
same value, so the terminal bank only needs one entry. -/
def star (n : ℕ) : RootedPorts (Option (Fin n)) where
  arity v := match v with | none => n | some _ => 0
  operand v := match v with | none => some | some _ => Fin.elim0
  outputCount := 2
  output _ := none

variable {n : ℕ}

/-- Load a chosen set of sources from an empty bank, keeping each
until the end. Work equals the number of chosen sources. -/
theorem sources (d : Finset (Fin n)) :
    ∃ u, valid (star n) Finset.univ ∅ u (d.image some) = true ∧
      high ∅ u ≤ d.card ∧ u.length = d.card := by
  induction d using Finset.induction_on with
  | empty => exact ⟨[],by simp [valid],le_rfl,rfl⟩
  | @insert i d hi ih =>
    obtain ⟨u,h,k,l⟩ := ih
    rw [Finset.card_insert_of_notMem hi,Finset.image_insert]
    refine ⟨u ++ [(some i,insert (some i) (d.image some))],
      (snoc _ _).mpr ⟨_,h,?_,rfl⟩,?_,by simp [l]⟩
    · refine decide_eq_true ⟨Finset.mem_univ _,by simp [hi],fun j => Fin.elim0 j,
        Finset.Subset.refl _,fun _ e => e⟩
    rw [high_snoc h]
    exact max_le (by omega) (Nat.add_le_add_right Finset.card_image_le _)

/-- A join of n inputs with duplicated output. The input cost is charged
even at the peak, and the duplicate readout consumes no second slot.

Exact simultaneous budgets for the star. The join needs every
source in memory at once, even if recomputation is permitted. -/
theorem star_frontier (n b k : ℕ) :
    (∃ u, valid (star n) Finset.univ ∅ u {none} = true ∧ high ∅ u ≤ b ∧ u.length ≤ k) ↔
      n+1 ≤ b ∧ n+1 ≤ k := by
  let d := (Finset.univ : Finset (Fin n)).image some
  have size : d.card = n := by simp [d,Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)]
  constructor
  · rintro ⟨u,h,l,m⟩
    have f := first_use h (v := none) (by simp) (by simp) d (Finset.Subset.refl _)
    rw [size,Finset.card_empty] at f
    omega
  rintro ⟨l,m⟩
  obtain ⟨u,h,bound,len⟩ := sources (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ,Fintype.card_fin] at bound len
  refine ⟨u ++ [(none,{none})],(snoc _ _).mpr ⟨_,h,?_,rfl⟩,?_,by simpa [len] using m⟩
  · exact decide_eq_true ⟨Finset.mem_univ _,by simp,fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i),by simp,fun _ _ => Finset.mem_singleton_self _⟩
  rw [high_snoc h]
  exact max_le (by omega) (Nat.add_le_add_right size.le 1 |>.trans l)

end Incidence.RootedPorts.Replay

namespace Incidence.ReplayChecks
open RootedPorts RootedPorts.Replay

/-- Six instructions suffice if four slots are available. -/
def direct : Plan (Fin 6) :=
  [(0,{0}),(1,{0,1}),(2,{0,1,2}),(3,{0,2,3}),(4,{0,4}),(5,{5})]

/-- On this network a fourth slot saves one computation. Neither
trade-off follows from the size of the final bank alone. -/
theorem frontier (b n : ℕ) :
    (∃ u, Feasible net Finset.univ b {5} u ∧ u.length ≤ n) ↔
      (3 ≤ b ∧ 7 ≤ n) ∨ (4 ≤ b ∧ 6 ≤ n) := by
  constructor
  · rintro ⟨u,⟨h,k⟩,l⟩
    have fan := (first_use h (v := 5) (by decide) (by decide) {0,4} (by decide)).1
    rw [show ({0,4} : State).card = 2 by decide] at fan
    by_cases e : high ∅ u ≤ 3
    · have r := lower true ∅ u h (fun _ => e)
      rw [show remaining true ∅ = 7 by decide] at r
      omega
    have r := lower false ∅ u h (by simp)
    rw [show remaining false ∅ = 6 by decide] at r
    omega
  rintro (⟨k,l⟩|⟨k,l⟩)
  · exact ⟨plan,⟨by decide,replay.2.1.le.trans k⟩,l⟩
  exact ⟨direct,⟨by decide,le_trans (by decide : high ∅ direct ≤ 4) k⟩,l⟩

end Incidence.ReplayChecks
