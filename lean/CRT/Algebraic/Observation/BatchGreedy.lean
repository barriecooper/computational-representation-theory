module

public import CRT.Algebraic.Observation.BatchRank

/-!
# Increasing-price selection in unit rank

A scan keeps a batch just when it increases rank. Its certificate records
that every price prefix spans all offers up to that price. Compare the
number of expensive selections at each threshold to prove optimality.
-/

@[expose] public section
noncomputable section
namespace Incidence.Batches
open Finset
variable {I V W : Type} [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  (F : I → V →ₗ[ℂ] W)

/-- Each purchasable label contributes at most one unit. -/
def UnitGain := ∀ i, rank F {i} ≤ 1

private theorem step (one : UnitGain F) (s : Finset I) (i : I) :
    rank F (insert i s) ≤ rank F s + 1 := by
  have h := diminishing F (empty_subset s) i
  rw [empty] at h
  have := one i
  change rank F (insert i ∅) ≤ 1 at this
  omega

/-- Independent cardinality bound in the chosen units. -/
theorem card_bound (one : UnitGain F) (s : Finset I) : rank F s ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [empty]
  | @insert i s h ih =>
    rw [card_insert_of_notMem h]
    exact (step F one s i).trans (Nat.add_le_add_right ih _)

/-- Dependence persists as the selected set grows. -/
theorem persists {s t : Finset I} (h : s ⊆ t) (i : I)
    (e : rank F (insert i s) = rank F s) : rank F (insert i t) = rank F t := by
  have a := diminishing F h i
  have b := mono F (subset_insert i t)
  omega

private theorem count (one : UnitGain F) (s t : Finset I) (p : I → ℕ) (k : ℕ)
    (h : ∀ i ∈ t, p i ≤ k → rank F (insert i s) = rank F s) :
    rank F (s ∪ t) ≤ rank F s + (t.filter fun i => ¬ p i ≤ k).card := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t m ih =>
    have a := ih fun j b => h j (mem_insert_of_mem b)
    rw [union_insert,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [m])]
      have := step F one (s ∪ t) i
      omega
    next n =>
      rw [persists F subset_union_left i (h i (mem_insert_self _ _) (not_not.mp n))]
      exact a

/-- A larger independent family can augment a smaller one. -/
theorem exchange (one : UnitGain F) (s t : Finset I)
    (a : rank F s = s.card) (b : rank F t = t.card) (lt : s.card < t.card) :
    ∃ i ∈ t, i ∉ s ∧ rank F (insert i s) = (insert i s).card := by
  by_contra! no
  have h (i : I) (m : i ∈ t) : rank F (insert i s) = rank F s := by
    by_cases e : i ∈ s
    · rw [insert_eq_of_mem e]
    have n := no i m e
    rw [card_insert_of_notMem e] at n
    have := step F one s i
    have := mono F (subset_insert i s)
    omega
  have r := count F one s t (fun _ => 0) 0 (fun i m _ => h i m)
  simp at r
  have z := mono F (show t ⊆ s ∪ t from subset_union_right)
  omega

omit [DecidableEq I] in
private theorem layers (p : I → ℕ) (s : Finset I) (n : ℕ) :
    (∑ k ∈ range n, (s.filter fun i => ¬ p i ≤ k).card) =
      ∑ i ∈ s, min (p i) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z : (s.filter fun i => ¬ p i ≤ n).card = ∑ i ∈ s, if ¬ p i ≤ n then 1 else 0 := by
      rw [sum_boole,Nat.cast_id]
    rw [sum_range_succ,ih,z,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega

/-- Optimality certificate for the increasing-price scan. Every skipped
label must be spanned by purchases no dearer than itself. Ties are free.
The comparison is against every spanning subset of the same pool. -/
theorem cheapest (one : UnitGain F) (p : I → ℕ) (pool b t : Finset I)
    (basis : rank F pool = b.card)
    (skip : ∀ i ∈ pool, rank F (insert i (b.filter fun j => p j ≤ p i)) =
      rank F (b.filter fun j => p j ≤ p i))
    (sub : t ⊆ pool) (full : rank F t = rank F pool) :
    ∑ i ∈ b, p i ≤ ∑ i ∈ t, p i := by
  let n := b.sup p
  have le (k : ℕ) : (b.filter fun i => ¬ p i ≤ k).card ≤
      (t.filter fun i => ¬ p i ≤ k).card := by
    let s := b.filter fun i => p i ≤ k
    have h := count F one s t p k (by
      intro i m a
      apply persists F _ i (skip i (sub m))
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans a⟩)
    have u := mono F (show t ⊆ s ∪ t from subset_union_right)
    have c := card_bound F one s
    have e := card_filter_add_card_filter_not (s := b) (fun i => p i ≤ k)
    unfold s at *
    omega
  have e := sum_le_sum (s := range n) fun k _ => le k
  rw [layers,layers] at e
  have a : (∑ i ∈ b, p i) = ∑ i ∈ b, min (p i) n :=
    sum_congr rfl fun i m => (min_eq_left (le_sup m)).symm
  rw [a]
  exact e.trans (sum_le_sum fun i _ => min_le_left _ _)

/-- Skipping only dependent offers preserves the full pool rank. -/
theorem complete (one : UnitGain F) (p : I → ℕ) (pool b : Finset I) (sub : b ⊆ pool)
    (skip : ∀ i ∈ pool, rank F (insert i (b.filter fun j => p j ≤ p i)) =
      rank F (b.filter fun j => p j ≤ p i)) :
    rank F b = rank F pool := by
  apply le_antisymm (mono F sub)
  have h := count F one b pool (fun _ => 0) 0
    (fun i m _ => persists F (filter_subset _ _) i (skip i m))
  simpa [union_eq_right.mpr sub] using h

end Incidence.Batches
