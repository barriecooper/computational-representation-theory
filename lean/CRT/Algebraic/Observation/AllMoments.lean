module

public import CRT.Algebraic.Observation.SpectralTransfer
public import CRT.Algebraic.Observation.SubsetProduct

/-!
# The Schatten price for every positive exponent

Sort the reversed products only after establishing the simultaneous
subset inequalities. Zero padding contributes no logarithms. The
earlier conditional power transfer now applies unconditionally.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Finset
variable {n k h : ℕ} {s : Fin n → ℝ} {A D : Sq n}

private theorem fromProducts (c : Fin n → ℝ) (z : ℕ → ℝ)
    (p : ∀ i, 0 ≤ c i) (q : ∀ i, 0 ≤ z i)
    (h : ∀ S : Finset (Fin n), (∀ i ∈ S, 0 < c i) →
      ∏ i ∈ S, c i ≤ ∏ j : Fin S.card, z j) :
    LogBound c (fun i => z i.val) := by
  let e := Tuple.sort (fun i => OrderDual.toDual (c i))
  have m : Antitone (c ∘ e) := fun _ _ a =>
    Tuple.monotone_sort (fun i => OrderDual.toDual (c i)) a
  let P (u : Fin n) := (univ.filter (· ≤ u)).filter (fun i => 0 < c (e i))
  have le (u) : ∏ i ∈ P u, c (e i) ≤ ∏ i ∈ P u, z i.val := by
    have g := h ((P u).map e.toEmbedding) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hj).2)
    rw [prod_map,card_map,Fin.prod_univ_eq_prod_range] at g
    have a : (P u).image Fin.val = range (P u).card := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have d : Iic i ⊆ P u := by
          intro j hj
          have w := mem_Iic.mp hj
          obtain ⟨t,v⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,w.trans (mem_filter.mp t).2⟩,
            v.trans_le (m w)⟩
        have := card_le_card d
        rw [Fin.card_Iic] at this
        exact mem_range.mpr this
      rw [card_range,card_image_of_injective _ Fin.val_injective]
    rw [← a,prod_image Fin.val_injective.injOn] at g
    exact g
  have pos (u i) (hi : i ∈ P u) : 0 < z i.val := by
    have r := (prod_pos (s := P u) (f := fun j => c (e j))
      fun _ hj => (mem_filter.mp hj).2).trans_le (le u)
    exact lt_of_le_of_ne (q _) (prod_ne_zero_iff.mp r.ne' i hi).symm
  refine ⟨e,m,fun i hi => pos i i (by simp [P,hi]),fun u => ?_⟩
  have g := Real.log_le_log (prod_pos (s := P u) (f := fun j => c (e j))
    fun _ hj => (mem_filter.mp hj).2) (le u)
  rw [Real.log_prod (fun _ hj => (show 0 < c (e _) from (mem_filter.mp hj).2).ne'),
    Real.log_prod (fun i hi => (pos u i hi).ne')] at g
  unfold P at g
  rw [sum_filter,sum_filter,sum_filter,sum_filter] at g
  refine le_trans (le_of_eq ?_) g
  apply sum_congr rfl
  intro i _
  by_cases a : 0 < c (e i)
  · simp only [ite_eq_left a]
  simp [le_antisymm (not_lt.mp a) (p _)]

/-- Opposite products are weakly log-majorized by the like-order
products of the singular lists of every fitting completion. -/
theorem pairedLog (p : ∀ i, 0 < s i) (m : Antitone s) (eq : n+h = 2*k)
    (fit : Fits A (spectrum s) D k) : LogBound (tailProducts h s) (likeProducts A D) := by
  apply fromProducts _ (fun i => (portMap A).singularValues i * (portMap D).singularValues i)
  · intro i
    unfold tailProducts
    split
    · exact mul_nonneg (p _).le (p _).le
    exact le_rfl
  · exact fun _ => mul_nonneg ((portMap A).singularValues_nonneg _)
      ((portMap D).singularValues_nonneg _)
  intro S v
  have a (i) (hi : i ∈ S) : h ≤ i.val := by
    by_contra t
    simpa [tailProducts,t] using v i hi
  exact (prod_congr rfl fun i hi => show tailProducts h s i = s i * s (flipAt h i) from
    ite_eq_left (a i hi)).le.trans (subsetProduct p m fit eq S a)

/-- Sharp all-program minimum in powered units for every p = 2q > 0.
For p below one this is a moment statement without a norm assertion. -/
theorem allMoments {q : ℝ} (p : ∀ i, 0 < s i) (m : Antitone s) (hq : 0 < q)
    (hn : h ≤ n) (eq : n+h = 2*k) :
    IsLeast (costs s k q) (pairSum h (fun i => s i ^ q)^2) :=
  priceOfLogBound p hq hn eq fun _ _ => pairedLog p m eq

end Incidence.Pure
