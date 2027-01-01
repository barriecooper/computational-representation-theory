module

public import CRT.Execution.Atlases.Dispatch
public import CRT.Representations.Feedback.ShiftFrontier

/-!
# Paying for a point lookup

The two-row table returns an owner key and the address at which to write.
The moving evaluator sends a modular address and decodes it at the other end.
`lookupWork` counts the actual dispatcher events, `reversal` compares with
tiles and `advance` explains why streaming has a different trace.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

open AtlasDispatch

variable {k : ℕ} [NeZero k] (p : 0 < k)

/-- Keys use full-width time quotients on the wire. The injective encoding
does not provision the unused keys. -/
def key {q : Fin k} : Labels q → Site k ⊕ Fin (k*k)
  | .inl (i,j) => .inl (i,⟨j.val,j.isLt.trans q.isLt⟩)
  | .inr j => .inr j

omit [NeZero k] in
/-- An owner can be identified unambiguously from the transmitted key. -/
theorem distinct {q : Fin k} : Function.Injective (key (q := q)) := by
  rintro (⟨i,j⟩|i) (⟨u,v⟩|u) <;> simp [key, Fin.ext_iff]

/-- A supplied cutoff, divisor and modulus occupy three table words.
The first evaluator divides twice. The fallback tests a constant and
converts in both directions. Instructions reside in fixed code. -/
def selector (cut : ℕ) :
    List (Chart (Site (k*k)) ((Site k ⊕ Fin (k*k)) × Site (k*k))) :=
  [⟨fun x => decide (x.2.val < cut),fun x => (.inl (tile p x),x),1,2,1,1⟩,
   ⟨fun _ => true,fun x =>
      let y := (decode (k*k)).symm x
      (.inr y.1,decode (k*k) y),1,2,0,1⟩]

/-- The table stores one cutoff and two evaluator parameters. -/
theorem tableSize (cut : ℕ) : storage 0 0 (selector p cut) = ⟨1,2,0,0⟩ := rfl

variable (q : Fin k)

/-- Both traces preserve the requested output address. They differ by
one tested row. The fallback's successful test is also charged. -/
theorem lookupTrace (x : Site (k*k)) :
    dispatch x (selector p (q.val*k)) =
      (some (key (slab p q x),x),
       if moving (slab p q x) then
         [.tested false 1,.tested true 1,.evaluated 2]
       else [.tested true 1,.evaluated 2]) := by
  by_cases h : x.2.val < q.val*k
  · simp [selector,dispatch,h,slab,moving,key,tile,block]
  · simp [selector,dispatch,h,slab,moving,key]
    rfl

/-- Address work across the full request in point lookup mode. -/
def work (cut : ℕ) := ∑ x, cost (dispatch x (selector p cut))

/-- All tiles can be served by the same code with the cutoff set to n. -/
theorem tileWork : work p (k*k) = 3*((k*k)*(k*k)) ∧
    ∀ x, (dispatch x (selector p (k*k))).1 = some (.inl (tile p x),x) := by
  have h (x : Site (k*k)) :
      dispatch x (selector p (k*k)) =
        (some (.inl (tile p x),x),[.tested true 1,.evaluated 2]) := by
    simp [selector,dispatch]
  refine ⟨?_,fun x => by rw [h]⟩
  simp [work,h,cost,Event.charge,Fintype.card_prod,Nat.mul_comm]

/-- Summing the actual two-row trace realises the unit differential. -/
theorem lookupWork : work p (q.val*k) = work p (k*k) + accesses (slab p q) moving := by
  have h (x : Site (k*k)) : cost (dispatch x (selector p (q.val*k))) =
      3 + if moving (slab p q x) then 1 else 0 := by
    rw [lookupTrace]
    split <;> rfl
  rw [(tileWork p).1]
  unfold work
  simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin]
  rw [← sum_filter]
  simp [accesses,Nat.mul_comm]

/-- With the same selector and common site costs, adding lookup work
reverses the strict slab saving. This does not compare arbitrary programs. -/
theorem reversal (a : 0 < q.val) (b : q.val+2 ≤ k) :
    price prev (slab p q) < price prev (tile p) ∧
    price prev (tile p) + work p (k*k) < price prev (slab p q) + work p (q.val*k) := by
  obtain ⟨lo,_,hi⟩ := cheaper p q a b
  have h := (paid _ _ (validSlab p q) (k := k) rfl (by omega)).2 lo
  rw [tile_optimal,lookupWork]
  omega

/-- In row order charge one frame test per row, two quotients per tile
site and one modular operation per suffix site (initialise or advance).
The bound compares that prescribed tally against the same scan on tiles. -/
theorem rowSaving (a : 0 < q.val) (b : q.val+2 ≤ k) :
    price prev (slab p q) + (k*k + 2*((k*k)*(q.val*k)) + accesses (slab p q) moving) <
    price prev (tile p) + (k*k + 2*((k*k)*(k*k))) := by
  have h := volume p q
  have g := (cheaper p q a b).2.2
  rw [tile_optimal]
  omega

variable {n : ℕ} [NeZero n]

/-- In a row scan incrementing the stored column once recovers the next
key. This identity is modular on addresses only. No edge is added. -/
theorem advance (i t : Fin n) : cyclic (i+1,t) = cyclic (i,t)+1 := by
  unfold cyclic
  simp only
  rw [add_sub_right_comm]

/-- In a column scan the space coordinate advances with time. The caller
still has to test for a fresh input at the spatial seam. -/
theorem follow (u t : Fin n) :
    (decode n (u,t+1)).1 = (decode n (u,t)).1 + 1 :=
  (add_assoc u t 1).symm

end Incidence.DiagonalShift
