module

public import CRT.Representations.Feedback.OwnerCost
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rectangular partition overhead for a diagonal shift

The first row and column supply independent inputs. A site elsewhere
copies the preceding diagonal site. Use `history` for arbitrary words and
tags. The key count in `rectangle_bound` charges entries on the least row
or column of each owner, including noncontiguous rectangles. Compare
`path_price` at the same capacity. Ghost reads are charged but do not
occupy owner slots.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open OwnerCost Finset
open scoped Classical

variable {n : ℕ} {I W : Type}

/-- Space first, time second, both starting at zero. -/
abbrev Site (n : ℕ) := Fin n × Fin n

/-- Non-wrapping shift. A self port marks a fresh incoming word. -/
def prev (x : Site n) : Site n :=
  if x.1.val = 0 ∨ x.2.val = 0 then x
  else (⟨x.1.val - 1, by omega⟩,⟨x.2.val - 1, by omega⟩)

/-- The path label is the shifted difference, leaving one idle label. -/
def path (x : Site n) : Fin (2*n) := ⟨x.1.val + n - x.2.val, by omega⟩

/-- Distinct incoming sites have independent path labels. -/
theorem boundary_injective {x y : Site n} (hx : prev x = x) (hy : prev y = y)
    (e : path x = path y) : x = y := by
  have a := congrArg (fun z : Site n => z.1.val) hx
  have b := congrArg (fun z : Site n => z.1.val) hy
  have c := congrArg Fin.val e
  simp only [prev, path] at a b c
  split at a <;> split at b <;> simp only at a b <;> apply Prod.ext <;> apply Fin.ext <;> omega

/-- Every non-source read is internal to its path. -/
theorem same (x : Site n) : path (prev x) = path x := by
  unfold prev
  split
  · rfl
  · apply Fin.ext
    simp only [path]
    omega

/-- A complete assignment for independently chosen path inputs and gate tags. -/
def history (v : Fin (2*n) → W) (tag : Site n → Bool) :
    Assignment (network (@prev n)) (words W) :=
  realize prev (fun x => v (path x)) (fun x => congrArg v (same x)) tag

/-- Reconstruct these same choices on any partition, including singleton
owners whose chart vertices overlap along each nontrivial read. -/
theorem recover (o : Site n → I) (v : Fin (2*n) → W) (tag : Site n → Bool) :
    (cover prev o).join ((cover prev o).split (history v tag)) = history v tag :=
  ((cover prev o).descent (words W)).left_inv _

/-- The owned sites exclude any read-only copies. -/
noncomputable def cells (o : Site n → I) (i : I) : Finset (Site n) :=
  univ.filter fun x => o x = i

/-- Membership tests ownership, independently of equality decision procedures. -/
theorem owned (o : Site n → I) (i : I) (x : Site n) : x ∈ cells o i ↔ o x = i := by
  simp [cells]

/-- A chart holds at most one side length worth of owned sites. -/
def Fits (o : Site n → I) : Prop := ∀ i, (cells o i).card ≤ n

/-- Each owner fibre factors independently. Empty factors and gaps are allowed. -/
def Rectangles (o : Site n → I) : Prop :=
  ∀ i, ∃ a b : Finset (Fin n), cells o i = a ×ˢ b

/-- Projection onto time is injective along a path. -/
theorem path_fits : Fits (@path n) := by
  intro i
  apply le_trans (b := (univ : Finset (Fin n)).card) _ (by simp)
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro x hx y hy e
  have eq := congrArg Fin.val (((owned _ _ _).mp hx).trans ((owned _ _ _).mp hy).symm)
  simp only [path] at eq
  exact Prod.ext (Fin.ext (by omega)) e

/-- Rectangular refinement of path ownership forces singleton or empty fibres. -/
theorem singleton (o : Site n → I) (p : I → Fin (2*n)) (h : ∀ x, p (o x) = path x)
    (r : Rectangles o) (i : I) : (cells o i).card ≤ 1 := by
  obtain ⟨a,b,ab⟩ := r i
  have eq (z : Site n) (hz : z ∈ a ×ˢ b) : path z = p i := by
    rw [← ab] at hz
    exact (h z).symm.trans (congrArg p (mem_filter.mp hz).2)
  rw [ab, card_le_one]
  intro x hx y hy
  have hz := eq (x.1,y.2) (mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).2⟩)
  have l := congrArg Fin.val ((eq x hx).trans hz.symm)
  have t := congrArg Fin.val ((eq y hy).trans hz.symm)
  simp only [path] at l t
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- At most two side lengths each for provisioning and incoming words. -/
theorem path_price : price prev (@path n) ≤ 4*n := by
  have b : (starts prev (@path n)).card ≤ (univ : Finset (Fin (2*n))).card := by
    apply card_le_card_of_injOn path (fun _ _ => mem_univ _)
    intro x hx y hy h
    exact boundary_injective (((mem_starts _ _ _).mp hx).resolve_right (not_not.mpr (same x)))
      (((mem_starts _ _ _).mp hy).resolve_right (not_not.mpr (same y))) h
  simp only [card_univ, Fintype.card_fin] at b
  unfold price
  rw [Fintype.card_fin]
  omega

private theorem entry (o : Site n → I) (i : I) (x : Site n)
    (hx : x ∈ cells o i)
    (first : ∀ y ∈ cells o i, x.1 ≤ y.1 ∨ x.2 ≤ y.2) :
    x ∈ (starts prev o).filter fun y => o y = i := by
  have hi : o x = i := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨(mem_starts _ _ _).mpr ?_, hi⟩
  by_cases e : o (prev x) = o x
  · have l := first (prev x) (mem_filter.mpr ⟨mem_univ _,e.trans hi⟩)
    left
    unfold prev at *
    split
    · rfl
    · simp [*, Fin.le_def] at l; omega
  · exact Or.inr e

-- One full side enters on the first occupied row, the other on the first column.
private theorem per_owner (o : Site n → I) (r : Rectangles o) (cap : Fits o)
    (k : ℕ) (size : n = k*k) (i : I) :
    (cells o i).card ≤ k * ((starts prev o).filter fun x => o x = i).card := by
  obtain ⟨a,b,ab⟩ := r i
  by_cases ha : a.Nonempty
  · by_cases hb : b.Nonempty
    · have row : b.card ≤ ((starts prev o).filter fun x => o x = i).card := by
        apply card_le_card_of_injOn (fun y => (a.min' ha,y))
        · intro y hy
          apply entry o i
          · rw [ab]
            exact mem_product.mpr ⟨min'_mem _ ha,hy⟩
          · rw [ab]
            exact fun z hz => Or.inl (min'_le a _ (mem_product.mp hz).1)
        · exact fun _ _ _ _ e => congrArg Prod.snd e
      have col : a.card ≤ ((starts prev o).filter fun x => o x = i).card := by
        apply card_le_card_of_injOn (fun x => (x,b.min' hb))
        · intro x hx
          apply entry o i
          · rw [ab]
            exact mem_product.mpr ⟨hx,min'_mem _ hb⟩
          · rw [ab]
            exact fun z hz => Or.inr (min'_le b _ (mem_product.mp hz).2)
        · exact fun _ _ _ _ e => congrArg Prod.fst e
      by_cases small : a.card ≤ k
      · rw [ab,card_product]
        exact Nat.mul_le_mul small row
      · exact (cap i).trans (size.le.trans (Nat.mul_le_mul_left k (by omega)))
    · simp [ab,not_nonempty_iff_eq_empty.mp hb]
  · simp [ab,not_nonempty_iff_eq_empty.mp ha]

/-- Rectangular partition overhead after re-optimisation. With side k² and
capacity k², even incoming words alone cost at least area divided by k. -/
theorem rectangle_bound [Fintype I] (o : Site n → I) (r : Rectangles o) (cap : Fits o)
    (k : ℕ) (size : n = k*k) : n*n ≤ k * (starts prev o).card := by
  classical
  have count (s : Finset (Site n)) :
      s.card = ∑ i, (s.filter fun x => o x = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have t := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => per_owner o r cap k size i)
  rw [← Finset.mul_sum, ← count] at t
  unfold cells at t
  rw [← count,card_univ,Fintype.card_prod,Fintype.card_fin] at t
  exact t

/-- No uniform price comparison after re-optimising. Choose k larger than
four times the proposed factor c. Every feasible rectangle partition then
loses to the same feasible path assignment by more than that factor. -/
theorem gap [Fintype I] (o : Site n → I) (r : Rectangles o) (cap : Fits o)
    (k c : ℕ) (size : n = k*k) (large : 4*c < k) :
    c * price prev (@path n) < price prev o := by
  have kp : 0 < k := by omega
  have np : 0 < n := size.symm ▸ Nat.mul_pos kp kp
  have small : c * price prev (@path n) < k*n := by
    calc
      _ ≤ c * (4*n) := Nat.mul_le_mul_left c path_price
      _ = 4*c*n := by rw [← Nat.mul_assoc,Nat.mul_comm c]
      _ < _ := Nat.mul_lt_mul_of_pos_right large np
  have big : k*n ≤ (starts prev o).card := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [← Nat.mul_assoc, ← size]
    exact rectangle_bound o r cap k size
  exact lt_of_lt_of_le small (big.trans (Nat.le_add_left _ _))

/-- A feasible rectangular competitor at every size, including the empty square. -/
theorem points : Rectangles (@id (Site n)) ∧ Fits (@id (Site n)) := by
  have eq (i : Site n) : cells id i = ({i.1} : Finset _) ×ˢ {i.2} := by
    ext x
    simp [owned, Prod.ext_iff]
  exact ⟨fun i => ⟨_,_,eq i⟩, fun i => by rw [eq, card_product]; simp; exact Nat.zero_lt_of_lt i.1.isLt⟩

/-- Relaxing capacity to the whole square admits one rectangular chart
with exactly the same incoming requests as the path plan. -/
theorem whole : Rectangles (fun _ : Site n => ()) ∧
    starts prev (fun _ : Site n => ()) = starts prev (@path n) := by
  constructor
  · intro i
    refine ⟨univ,univ,?_⟩
    ext x
    simp [owned]
  · ext x
    simp [mem_starts, same]

/-- Two disjoint singleton values can agree vacuously on overlaps yet
disagree on the read into the opposite corner. -/
theorem missed :
    ¬ ∃ a : Assignment (network (@prev 2)) (words (Fin 2)), a.vertex () = Prod.fst :=
  crossing prev Prod.fst ((1,1) : Site 2) (by decide)

/-- Singleton refinement of paths actually transports the chosen gate tags
and remote reads. Joining the overlapping charts recovers the input history. -/
theorem point_recovery (v : Fin (2*n) → W) (tag : Site n → Bool) :
    (cover prev id).join ((cover prev path).pull (cover prev id)
      (refine prev path id path (fun _ => rfl))
      ((cover prev path).split (history v tag))) = history v tag := by
  rw [SiteCover.naturality, Assignment.restrict_id, recover]

/-- Two gate implementations may agree everywhere on visible sites yet
fail agreement on a duplicated occurrence. -/
theorem hidden (v : Fin (2*n) → W) (x : Site n) :
    (history v (fun _ => false)).vertex = (history v (fun _ => true)).vertex ∧
    (history v (fun _ => false)).occurrence () x ≠
      (history v (fun _ => true)).occurrence () x :=
  ⟨rfl,fun e => Bool.false_ne_true (congrArg Prod.snd e)⟩

end Incidence.DiagonalShift
