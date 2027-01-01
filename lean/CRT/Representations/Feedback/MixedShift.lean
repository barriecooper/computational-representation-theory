module

public import CRT.Representations.Feedback.MovingFrame

/-!
# Mixed rectangular owners

Choose a frame once per label. The full owned fibre must factor there.
`necessary` charges the stationary part without knowing the shape of
its neighbours. `paid` shows how the choice changes if every moving
access incurs one extra unit. The endpoint plans use no spare labels.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

variable {n k : ℕ} {I : Type} (o : Site n → I) (m : I → Bool)

/-- Number of owned destinations served in moving coordinates. -/
def accesses : ℕ := (univ.filter fun x => m (o x) = true).card

/-- Every label has its own coordinate system, even if it owns no sites. -/
def Mixed [NeZero n] : Prop :=
  Fits o ∧ ∀ i, ∃ a b : Finset (Fin n),
    (if m i then cells (o ∘ decode n) i else cells o i) = a ×ˢ b

variable [NeZero n] [Fintype I]

/-- Two independent lower bounds at any feasible moving-access cap.
The second inequality also gives the inverse bound without division. -/
theorem necessary (ok : Mixed o m) (size : n = k*k) {M : ℕ} (h : accesses o m ≤ M) :
    3*n - 1 ≤ price prev o ∧ 2*(n*n) ≤ k * price prev o + 2*M := by
  refine ⟨unrestricted_lower (NeZero.pos _) o ok.1, ?_⟩
  let s := univ.filter fun x => ¬m (o x) = true
  have localCharge (i : I) :
      2 * (s.filter fun x => o x = i).card ≤
        k * (((starts prev o).filter fun x => o x = i).card + 1) := by
    by_cases a : m i = true
    · have nil : (s.filter fun x => o x = i) = ∅ := by
        ext x
        simp [s]
        grind
      simp [nil]
    · have sub : (s.filter fun x => o x = i) ⊆ cells o i :=
        fun x hx => (owned _ _ _).mpr (mem_filter.mp hx).2
      apply (Nat.mul_le_mul_left 2 (card_le_card sub)).trans
      exact fibre_bound o ok.1 k size i (by simpa [a] using ok.2 i)
  have total (t : Finset (Site n)) :
      t.card = ∑ i, (t.filter fun x => o x = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have b := sum_le_sum (s := univ) (fun i _ => localCharge i)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← total, ← total, sum_const, card_univ] at b
  have splitCount : accesses o m + s.card = n*n := by
    unfold accesses s
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [price, Nat.add_comm (Fintype.card I)]
  have c : 2 * s.card ≤ k * ((starts prev o).card + Fintype.card I) := by simpa using b
  omega

/-- With a unit toll in addition to interface price, tiles are optimal
against all mixed plans. Positive moving volume loses strictly for k > 2. -/
theorem paid (ok : Mixed o m) (size : n = k*k) (big : 2 < k) :
    2*k*n ≤ price prev o + accesses o m ∧
    (0 < accesses o m → 2*k*n < price prev o + accesses o m) := by
  have b := (necessary o m ok size le_rfl).2
  have e : 2*(n*n) = k*(2*k*n) := by rw [size]; ring
  rw [e] at b
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    rw [Nat.mul_add]
    exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ big.le) _)
  · intro a
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [Nat.mul_add]
    exact b.trans_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right big a) _)

/-- Full moving access admits the unrestricted optimum, now with genuinely
rectangular fibres in the decoded coordinates. -/
theorem allMoving (n : ℕ) [NeZero n] :
    Mixed (@cyclic n) (fun _ => true) ∧ accesses (@cyclic n) (fun _ => true) = n*n ∧
    price prev (@cyclic n) = 3*n - 1 := by
  refine ⟨⟨cyclic_fits (NeZero.pos _),fun i => ⟨{i},univ,?_⟩⟩,?_,
    (cyclic_optimal (NeZero.pos _)).2⟩
  · ext y
    simp only [ite_true,owned,Function.comp_apply,mem_product,mem_singleton,mem_univ,and_true]
    change y.1 + y.2 - y.2 = i ↔ y.1 = i
    rw [add_sub_cancel_right]
  · simp [accesses, Fintype.card_prod]

/-- Zero moving access admits square tiles at the sharp stationary price. -/
theorem allFixed [NeZero k] (p : 0 < k) :
    Mixed (tile p) (fun _ => false) ∧ accesses (tile p) (fun _ => false) = 0 ∧
    price prev (tile p) = 2*k*(k*k) :=
  ⟨⟨(tile_fits p).2,by simpa using (show ∀ i, ∃ a b, cells (tile p) i = a ×ˢ b
    from (tile_fits p).1)⟩,by simp [accesses],tile_optimal p⟩

end Incidence.DiagonalShift
