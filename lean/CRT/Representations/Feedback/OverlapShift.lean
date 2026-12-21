module

public import CRT.Representations.Feedback.Replica
public import CRT.Representations.Feedback.DiagonalShift

/-!
# Overlapping rectangular footprints on the open shift

`incoming` counts dependency paths through a footprint, without requiring
its output owners to fill it. `separation` compares every such plan with
actual path computation and recovers the complete tagged history.
`twins` duplicates work legally and `padded` tests owner-only capacity.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open OwnerCost Finset
open scoped Classical

variable {n : ℕ} {I W : Type}

/-- Non-source copies read strictly earlier times, even across charts. -/
theorem earlier (x : Site n) (h : prev x ≠ x) : (prev x).2.val < x.2.val := by
  unfold prev at *
  split
  · simp [*] at h
  · simp only
    omega

/-- The capacity applies to the reserved region, even unused slots. -/
def Capacity (P : Replica (@prev n) I) : Prop := ∀ i, (P.footprint i).card ≤ n

/-- Shape constrains only the footprint, independently for each chart. -/
def Boxes (P : Replica (@prev n) I) : Prop :=
  ∀ i, ∃ a b : Finset (Fin n), P.footprint i = a ×ˢ b

/-- Each projection is injective on one path. The square of its owned
population therefore fits in the area of its chart. -/
theorem path_limit (P : Replica (@prev n) I) (r : Boxes P) (cap : Capacity P)
    (k : ℕ) (size : n = k*k) (i : I) (l : Fin (2*n)) :
    (univ.filter fun x => P.owner x = i ∧ path x = l).card ≤ k := by
  obtain ⟨a,b,ab⟩ := r i
  let s := univ.filter fun x => P.owner x = i ∧ path x = l
  have sub (x : Site n) (hx : x ∈ s) : x ∈ a ×ˢ b := by
    rw [← ab, ← (mem_filter.mp hx).2.1]
    exact P.inside _ (P.runs x)
  have eq (x : Site n) (hx : x ∈ s) (y : Site n) (hy : y ∈ s) :
      x.1.val + n - x.2.val = y.1.val + n - y.2.val :=
    congrArg Fin.val ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  have left : s.card ≤ a.card := by
    apply card_le_card_of_injOn Prod.fst (fun x h => (mem_product.mp (sub x h)).1)
    intro x hx y hy e
    have := eq x hx y hy
    exact Prod.ext e (Fin.ext (by omega))
  have right : s.card ≤ b.card := by
    apply card_le_card_of_injOn Prod.snd (fun x h => (mem_product.mp (sub x h)).2)
    intro x hx y hy e
    have := eq x hx y hy
    exact Prod.ext (Fin.ext (by omega)) e
  apply Nat.mul_self_le_mul_self_iff.mp
  exact (Nat.mul_le_mul left right).trans (by rw [← card_product, ← ab, ← size]; exact cap i)

/-- Overlapping rectangles with replication still require at least k³
paid entries at side k², even with arbitrary ownership and no replica fee. -/
theorem incoming [Fintype I] (P : Replica (@prev n) I) (r : Boxes P) (cap : Capacity P)
    (k : ℕ) (pos : 0 < k) (size : n = k*k) : k*n ≤ P.entries := by
  have t := P.charging path same k (path_limit P r cap k size)
  rw [Fintype.card_prod,Fintype.card_fin] at t
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, ← size]
  exact t

/-- The old path assignment as an active computation with no replicas. -/
noncomputable def trails (n : ℕ) :=
  Replica.partition (@prev n) path (fun x => x.2.val) earlier

/-- For any requested words and tags the same history is recovered in both
plans. Uniform comparison fails even when the rectangle plan can be
chosen after the request and can replicate for free. -/
theorem separation [Fintype I] (P : Replica (@prev n) I) (r : Boxes P) (cap : Capacity P)
    (k c fee : ℕ) (size : n = k*k) (large : 4*c < k)
    (v : Fin (2*n) → W) (tag : Site n → Bool) :
    Capacity (trails n) ∧
    (trails n).charts.join ((trails n).charts.split (history v tag)) = history v tag ∧
    P.charts.join (P.charts.split (history v tag)) = history v tag ∧
    c * (trails n).cost fee < P.cost fee := by
  refine ⟨path_fits, (trails n).recover _, P.recover _, ?_⟩
  have pos : 0 < k := by omega
  have np : 0 < n := size.symm ▸ Nat.mul_pos pos pos
  unfold trails
  rw [Replica.partition_cost]
  calc
    _ ≤ c * (4*n) := Nat.mul_le_mul_left c path_price
    _ = 4*c*n := by rw [← Nat.mul_assoc,Nat.mul_comm c]
    _ < k*n := Nat.mul_lt_mul_of_pos_right large np
    _ ≤ P.entries := incoming P r cap k pos size
    _ ≤ P.cost fee := by unfold Replica.cost; omega

/-- Two distinct chart labels execute each gate, only the first owns it.
The second must independently obtain the read and retain the same tag. -/
def twins (n : ℕ) : Replica (@prev n) (Site n × Bool) where
  footprint i := {i.1}
  active i := {i.1}
  inside _ := Subset.rfl
  owner x := (x,false)
  runs _ := mem_singleton_self _
  rank x := x.2.val
  earlier := earlier

/-- Feasible overlapping rectangles with genuine non-owner computation.
A ghost predecessor alone cannot supply either chart for free. -/
theorem duplicate (x : Site n) :
    Boxes (twins n) ∧ Capacity (twins n) ∧
    x ∈ (twins n).paid (x,false) ∧ x ∈ (twins n).paid (x,true) := by
  have paid (b : Bool) : x ∈ (twins n).paid (x,b) := by
    rw [Replica.billed]
    simp only [twins,mem_singleton]
    exact ⟨trivial,Classical.em _⟩
  refine ⟨?_,?_,paid false,paid true⟩
  · intro i
    refine ⟨{i.1.1},{i.1.2},?_⟩
    ext y
    simp [twins,Prod.ext_iff]
  · intro i
    simp only [twins,card_singleton]
    exact Nat.zero_lt_of_lt x.1.isLt

/-- Give each path a whole square reservation, without changing execution. -/
noncomputable def padded (n : ℕ) : Replica (@prev n) (Fin (2*n)) :=
  { trails n with footprint := fun _ => univ, inside := fun _ => subset_univ _ }

/-- If only owners count, rectangular reservations can conceal the cheap
path plan. For side greater than one this violates whole-footprint capacity. -/
theorem slack (h : 1 < n) (fee : ℕ) :
    Boxes (padded n) ∧ Fits (padded n).owner ∧ ¬ Capacity (padded n) ∧
    (padded n).cost fee ≤ 4*n := by
  refine ⟨?_,path_fits,?_,?_⟩
  · intro i
    exact ⟨univ,univ,by ext; simp [padded]⟩
  · intro small
    have t := small ⟨0,by omega⟩
    simp only [padded,card_univ,Fintype.card_prod,Fintype.card_fin] at t
    have := Nat.mul_lt_mul_of_pos_right h (show 0 < n by omega)
    omega
  · change (trails n).cost fee ≤ _
    rw [trails,Replica.partition_cost]
    exact path_price

end Incidence.DiagonalShift
