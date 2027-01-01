module

public import CRT.Representations.Feedback.MixedShift

/-!
# Switching from tiles to columns

Use the first q whole time blocks for stationary tiles and the rest
for moving columns. `validSlab` checks both shapes. `slabPrice` pays
again at the interface, including the open spatial seam.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

variable {k : ℕ} [NeZero k] (p : 0 < k) (q : Fin k)

/-- One label per actual tile and per column of the nonempty suffix. -/
abbrev Labels {k : ℕ} (q : Fin k) := (Fin k × Fin q.val) ⊕ Fin (k*k)

/-- The sum tag determines the chart frame. -/
def moving {k : ℕ} {q : Fin k} : Labels q → Bool
  | .inl _ => false
  | .inr _ => true

/-- Branch on the first suffix time. The two branches use respectively
two block quotients and one modular difference. -/
def slab (x : Site (k*k)) : Labels q :=
  if h : x.2.val < q.val*k then
    .inl (block p x.1, ⟨x.2.val / k, (Nat.div_lt_iff_lt_mul p).mpr h⟩)
  else .inr (cyclic x)

/-- Every moving owner gets a site at the interface, even for a one-row suffix. -/
theorem slab_onto : Function.Surjective (slab p q) := by
  rintro (⟨i,j⟩|i)
  · have h : j.val*k < q.val*k := Nat.mul_lt_mul_of_pos_right j.isLt p
    refine ⟨(base p i, ⟨j.val*k, h.trans (base p q).isLt⟩), ?_⟩
    simp [slab, h, block_base, Nat.mul_div_cancel _ p]
  · refine ⟨(i + base p q, base p q), ?_⟩
    simp [slab, cyclic, base]

omit [NeZero k] in
private theorem first (i : Fin k × Fin q.val) (x : Site (k*k)) :
    slab p q x = .inl i ↔ block p x.1 = i.1 ∧ (block p x.2).val = i.2.val := by
  unfold slab
  split
  · simp [Prod.ext_iff, Fin.ext_iff, block]
  · have small := (Nat.div_lt_iff_lt_mul p).not.mpr (by assumption :
      ¬x.2.val < q.val*k)
    simp only [block, reduceCtorEq, false_iff]
    omega

omit [NeZero k] in
private theorem last (i : Fin (k*k)) (x : Site (k*k)) :
    slab p q x = .inr i ↔ cyclic x = i ∧ q.val*k ≤ x.2.val := by
  unfold slab
  split <;> simp_all

/-- A slab is a legal mixed plan. The right fibres factor only after
decoding. The first and last row of a column need not have the same input. -/
theorem validSlab : Mixed (slab p q) moving := by
  constructor
  · rintro (i|i)
    · let j : Fin k := ⟨i.2.val,i.2.isLt.trans q.isLt⟩
      apply le_trans _ ((tile_fits p).2 (i.1,j))
      apply card_le_card
      intro x hx
      rw [owned, first] at hx
      exact (owned _ _ _).mpr (Prod.ext hx.1 (Fin.ext hx.2))
    · apply le_trans _ (cyclic_fits (Nat.mul_pos p p) i)
      apply card_le_card
      intro x hx
      rw [owned,last] at hx
      exact (owned _ _ _).mpr hx.1
  · rintro (i|i)
    · refine ⟨univ.filter fun x => block p x = i.1,
        univ.filter fun t => (block p t).val = i.2.val, ?_⟩
      ext x
      simp [moving,owned,first]
    · refine ⟨{i},univ.filter fun t : Fin (k*k) => q.val*k ≤ t.val,?_⟩
      ext x
      simp only [moving,ite_true,owned,Function.comp_apply,last,mem_product,
        mem_singleton,mem_filter,mem_univ,true_and]
      change (x.1 + x.2 - x.2 = i ∧ q.val*k ≤ x.2.val) ↔ _
      rw [add_sub_cancel_right]

include p in
omit [NeZero k] in
private theorem earlyCount :
    (univ.filter fun t : Fin (k*k) => t.val < q.val*k).card = q.val*k := by
  apply Eq.trans _ (Fintype.card_fin (q.val*k))
  rw [← card_univ]
  apply card_bij' (fun t h => ⟨t.val,(mem_filter.mp h).2⟩)
    (fun t _ => ⟨t.val,t.isLt.trans (Nat.mul_lt_mul_of_pos_right q.isLt p)⟩)
  · intros; rfl
  · intros; rfl
  · simp
  · intro t _
    exact mem_filter.mpr ⟨mem_univ _,t.isLt⟩

omit [NeZero k] in
/-- The quota spent plus the stationary volume is the whole request. -/
theorem volume :
    accesses (slab p q) moving + (k*k)*(q.val*k) = (k*k)*(k*k) := by
  have e : (univ.filter fun x => ¬moving (slab p q x) = true) =
      univ ×ˢ (univ.filter fun t : Fin (k*k) => t.val < q.val*k) := by
    ext x
    rw [mem_filter,mem_product,mem_filter]
    simp only [mem_univ,true_and,slab]
    split <;> simp_all [moving]
  have h := card_filter_add_card_filter_not (s := univ) (fun x => moving (slab p q x) = true)
  rw [e, card_product, earlyCount p q, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin] at h
  exact h

private def rows (j : Fin q.val) : Fin (k*k) := base p ⟨j.val,j.isLt.trans q.isLt⟩

private theorem pointsPaid :
    starts prev (slab p q) ⊆
      ((univ.image (base p)) ×ˢ (univ.filter fun t => t.val < q.val*k)) ∪
      (univ ×ˢ univ.image (rows p q)) ∪
      ({0} ×ˢ (univ.filter fun t => ¬t.val < q.val*k)) ∪
      (univ ×ˢ {base p q}) := by
  intro x hx
  simp only [mem_union,mem_product,mem_filter,mem_univ,mem_singleton,true_and]
  by_contra! bad
  have inside (a : 0 < x.1.val) (b : 0 < x.2.val) : slab p q (prev x) ≠ slab p q x := by
    apply ((mem_starts _ _ _).mp hx).resolve_left
    intro h
    have eq := congrArg (fun z : Site (k*k) => z.2.val) h
    simp [prev,a.ne',b.ne'] at eq
    omega
  by_cases h : x.2.val < q.val*k
  · have left : x.1 ∉ univ.image (base p) := fun e => by
      exact (bad.1.1.1 e).not_gt h
    have right : x.2 ∉ univ.image (base p) := by
      rintro hy
      obtain ⟨j,_,e⟩ := mem_image.mp hy
      have lt : j.val < q.val := by
        rw [← e] at h
        exact Nat.lt_of_mul_lt_mul_right h
      exact bad.1.1.2 (mem_image.mpr ⟨⟨j.val,lt⟩,mem_univ _,e⟩)
    obtain ⟨a,ha⟩ := before p _ left
    obtain ⟨b,hb⟩ := before p _ right
    apply inside a b
    have lo : x.2.val - 1 < q.val*k := by omega
    simp [slab,prev,a.ne',b.ne',h,lo,block,ha,hb]
  · have a : 0 < x.1.val := Nat.pos_of_ne_zero fun eq =>
      h (bad.1.2 (Fin.ext eq))
    have g : x.2.val ≠ q.val*k := fun e => bad.2 (Fin.ext e)
    have b : 0 < x.2.val := by omega
    have hh : ¬(prev x).2.val < q.val*k := by
      simp [prev,a.ne',b.ne']
      omega
    apply inside a b
    simp [slab,h,hh,cyclic_same]

/-- Uniform upper bound. The extra three sides cover column setups,
the interface row and the seam together with the tile setups. -/
theorem slabPrice : price prev (slab p q) ≤ 2*(k*k)*q.val + 3*(k*k) := by
  have late := card_filter_add_card_filter_not (s := univ)
    (fun t : Fin (k*k) => t.val < q.val*k)
  rw [earlyCount p q, card_univ, Fintype.card_fin] at late
  have unionBound {X : Type} [DecidableEq X] (a b c d : Finset X) :
      (a ∪ b ∪ c ∪ d).card ≤ a.card + b.card + c.card + d.card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)
  have h := (card_le_card (pointsPaid p q)).trans (unionBound _ _ _ _)
  simp only [card_product,card_singleton,one_mul,mul_one,card_univ,Fintype.card_fin,
    earlyCount p q] at h
  have b : (univ.image (base p)).card ≤ k := card_image_le.trans (by simp)
  have c : (univ.image (rows p q)).card ≤ q.val := card_image_le.trans (by simp)
  rw [price, show Fintype.card (Labels q) = k*q.val + k*k by
    simp [Labels,Fintype.card_sum,Fintype.card_prod]]
  nlinarith [Nat.mul_le_mul_right (q.val*k) b,Nat.mul_le_mul_left (k*k) c]

end Incidence.DiagonalShift
