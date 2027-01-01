module

public import CRT.Representations.Feedback.ShiftSlab

/-!
# How much access does a communication cap force?

`sandwich` compares existence over all finite owner types with a linear
test, within five side lengths of interface budget. `cheaper` decides
strict savings before any asymptotic interpretation. The positive side
condition allows n = 1.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

variable {k n : ℕ}

/-- The resource region at fixed capacity n. A witness supplies a partition
and a frame per chart. Its complete tagged solutions are given by `recover`. -/
def Possible (n : ℕ) [NeZero n] (M B : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (o : Site n → I) (m : I → Bool),
    Mixed o m ∧ accesses o m ≤ M ∧ price prev o ≤ B

/-- Keep the same plan under either relaxation. -/
theorem relaxCaps [NeZero n] {M B M' B' : ℕ} (h : Possible n M B)
    (a : M ≤ M') (b : B ≤ B') : Possible n M' B' := by
  obtain ⟨I,t,o,m,r,u,v⟩ := h
  exact ⟨I,t,o,m,r,u.trans a,v.trans b⟩

variable [NeZero k] (p : 0 < k)

include p in
/-- Exact onset of feasibility with no moving access and with full access. -/
theorem extremes (B : ℕ) :
    (Possible (k*k) 0 B ↔ 2*k*(k*k) ≤ B) ∧
    (Possible (k*k) ((k*k)*(k*k)) B ↔ 3*(k*k) - 1 ≤ B) := by
  obtain ⟨a,b,c⟩ := allFixed p
  obtain ⟨d,e,f⟩ := allMoving (k*k)
  refine ⟨⟨?_,fun h => ⟨_,inferInstance,tile p,_,a,b.le,c.le.trans h⟩⟩,
    ⟨?_,fun h => ⟨_,inferInstance,cyclic,_,d,e.le,f.le.trans h⟩⟩⟩
  · rintro ⟨I,t,o,m,ok,u,v⟩
    have h := (necessary o m ok (k := k) rfl u).2
    apply Nat.le_of_mul_le_mul_left _ p
    rw [show k * (2*k*(k*k)) = 2*((k*k)*(k*k)) by ring]
    simpa using h.trans (Nat.add_le_add (Nat.mul_le_mul_left k v) le_rfl)
  · rintro ⟨I,t,o,m,ok,u,v⟩
    exact (necessary o m ok (k := k) rfl u).1.trans v

include p in
/-- At cap M buy as many whole k-row suffix blocks as fit. Given a
lower-test budget B this costs at most B + 5n. No real rounding oracle. -/
theorem sandwich {M B : ℕ} (cap : M ≤ (k*k)*(k*k)) :
    (Possible (k*k) M B →
      3*(k*k) - 1 ≤ B ∧ 2*((k*k)*(k*k)) ≤ k*B + 2*M) ∧
    (2*((k*k)*(k*k)) ≤ k*B + 2*M → Possible (k*k) M (B + 5*(k*k))) := by
  constructor
  · rintro ⟨I,t,o,m,ok,u,v⟩
    obtain ⟨a,b⟩ := necessary o m ok (k := k) rfl u
    exact ⟨a.trans v,b.trans (Nat.add_le_add (Nat.mul_le_mul_left k v) le_rfl)⟩
  intro test
  let w := k*(k*k)
  let b := M / w
  have pw : 0 < w := Nat.mul_pos p (Nat.mul_pos p p)
  have total : (k*k)*(k*k) = k*w := by unfold w; ring
  have used : b*w ≤ M := Nat.div_mul_le_self M w
  have high : M < (b+1)*w := (Nat.div_lt_iff_lt_mul pw).mp (Nat.lt_succ_self b)
  have limit := Nat.le_of_mul_le_mul_right (used.trans (cap.trans total.le)) pw
  have bound : 2*(k*k)*(k-b) ≤ B + 2*(k*k) := by
    apply Nat.le_of_mul_le_mul_left _ p
    have a := congrArg (· * w) (Nat.sub_add_cancel limit)
    rw [total] at test
    rw [Nat.add_mul] at a high
    rw [show k*(2*(k*k)*(k-b)) = 2*((k-b)*w) by unfold w; ring, Nat.mul_add,
      show k*(2*(k*k)) = 2*w by unfold w; ring]
    omega
  by_cases z : b = 0
  · rw [z,Nat.sub_zero,show 2*(k*k)*k = 2*k*(k*k) by ring] at bound
    exact relaxCaps ((extremes p _).1.mpr bound) (Nat.zero_le _) (by omega)
  let q : Fin k := ⟨k-b,Nat.sub_lt p (Nat.pos_of_ne_zero z)⟩
  refine ⟨Labels q,inferInstance,slab p q,moving,validSlab p q,?_,(slabPrice p q).trans ?_⟩
  · have a := volume p q
    rw [show k*k*(q.val*k) = (k-b)*w by change k*k*((k-b)*k) = _; unfold w; ring,
      total] at a
    have eq := congrArg (· * w) (Nat.sub_add_cancel limit)
    rw [Nat.add_mul] at eq
    omega
  · change 2*(k*k)*(k-b) + 3*(k*k) ≤ _
    omega

/-- Leave at least two time blocks for columns and at least one for tiles.
The cap spent excludes all-moving plans. Every all-stationary plan loses. -/
theorem cheaper (q : Fin k) (a : 0 < q.val) (b : q.val + 2 ≤ k) :
    0 < accesses (slab p q) moving ∧ accesses (slab p q) moving < (k*k)*(k*k) ∧
    price prev (slab p q) < 2*k*(k*k) := by
  have eq := volume p q
  have n := Nat.mul_pos p p
  have hi := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right q.isLt p) n
  have lo := Nat.mul_pos n (Nat.mul_pos a p)
  refine ⟨by omega,by omega,(slabPrice p q).trans_lt ?_⟩
  nlinarith [Nat.mul_le_mul_left (k*k) b]

include p in
/-- No constant interface inflation transports all moving plans back
to stationary rectangles at unchanged capacity. For any proposed factor
c take k = 2c + 1. This even rules out an unrelated stationary replacement. -/
theorem obstruction (c : ℕ) (large : 3*c < 2*k) :
    Possible (k*k) ((k*k)*(k*k)) (3*(k*k)-1) ∧
    ¬Possible (k*k) 0 (c*(3*(k*k)-1)) := by
  rw [(extremes p _).2,(extremes p _).1]
  refine ⟨le_rfl,not_le.mpr ?_⟩
  have h := Nat.mul_lt_mul_of_pos_right large (Nat.mul_pos p p)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.sub_le _ 1))
    (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)

end Incidence.DiagonalShift
