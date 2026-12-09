module

public import CRT.Transformations.Reciprocal.Localization
public import CRT.Transformations.Reciprocal.Compiler
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Incidence.ReciprocalPartition

open scoped BigOperators
open ReciprocalSchedule

variable {I G R : Type*} [DecidableEq I] [DecidableEq G] [CommRing R]

/-- The caller supplies stable enumeration orders. The type certifies coverage
and excludes duplicate appearances within each supplied order. -/
structure Orders (p : Partition I G) where
  groups : List G
  members : G → List I
  groups_nodup : groups.Nodup
  members_nodup : ∀ j, (members j).Nodup
  groups_set : groups.toFinset = p.groups
  members_set : ∀ j, (members j).toFinset = p.members j

variable {p : Partition I G}

theorem Orders.totalLength (o : Orders p) :
    (o.groups.map fun j => (o.members j).length).sum = p.pairs.card := by
  rw [← p.sum_card_members, ← o.groups_set, List.sum_toFinset _ o.groups_nodup]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [← o.members_set, List.toFinset_card_of_nodup (o.members_nodup j)]

/-- The forward program takes supplied singleton reciprocals, and emits the
charged program's accumulator in each group in the supplied order. -/
def Orders.forwardRun (o : Orders p) (r : I → R) : List (Option R) :=
  o.groups.map fun j =>
    (run (fun _ => none) (fun key => key.elim 1 r) (accumulate (o.members j))).map
      (fun state => state none)

theorem Orders.forwardRun_eq (o : Orders p) (r : I → R) :
    o.forwardRun r = o.groups.map fun j => some (forward (p.members j) r) := by
  unfold Orders.forwardRun
  apply List.map_congr_left
  intro j _
  rw [run_accumulate]
  simp [forward, product, ← o.members_set, List.prod_toFinset _ (o.members_nodup j)]

/-- Reverse preparation retains one determinant per member. The grouped
reciprocals are supplied separately from preparation. -/
def Orders.prepare (o : Orders p) (u v : I → R) : List (G × List R) :=
  o.groups.map fun j => (j, (o.members j).map fun i => determinant (u i) (v i))

/-- Each group runs in a fresh register file, so groups share immutable
supplied determinants but cannot overwrite one another's scratch. -/
def Orders.reverseRun (o : Orders p) (d : I → R) (s : G → R) : List (Option (List R)) :=
  o.groups.map fun j => runComplementCode (s j) ((o.members j).map d)

private theorem Orders.reconstruct_at_split (o : Orders p) (d : I → R) (s : G → R) {j : G}
    {before after : List I} {i : I} (h : o.members j = before ++ i :: after) :
    (reconstruct (s j) ((o.members j).map d)).1[before.length]? =
      some (reverse (p.members j) d (s j) i) := by
  have hi : i ∉ before ++ after := by
    have hn := o.members_nodup j
    rw [h, List.nodup_append] at hn
    have h₁ : i ∉ before := fun hb => hn.2.2 i hb i (by simp) rfl
    have h₂ : i ∉ after := (List.nodup_cons.mp hn.2.1).1
    simp [h₁, h₂]
  have he : (before ++ after).toFinset = (p.members j).erase i := by
    ext k
    rw [← o.members_set, h]
    by_cases hk : k = i
    · subst k
      simpa using hi
    · simp [hk]
  have hn : (before ++ after).Nodup := by
    have hh := o.members_nodup j
    rw [h, List.nodup_append] at hh
    exact List.nodup_append.mpr ⟨hh.1, (List.nodup_cons.mp hh.2.1).2,
      fun a ha b hb => hh.2.2 a ha b (by simp [hb])⟩
  rw [h, List.map_append, List.map_cons]
  have ht := ReciprocalSchedule.reconstruct_at_split (s j) (before.map d) (after.map d) (d i)
  rw [List.length_map] at ht
  rw [ht]
  simp only [reverse, complement, product, ← he, List.prod_toFinset _ hn,
    List.map_append, List.prod_append, mul_assoc]

theorem Orders.reverseRun_eq (o : Orders p) (d : I → R) (s : G → R) :
    o.reverseRun d s =
      o.groups.map fun j => some ((o.members j).map fun i => reverse (p.members j) d (s j) i) := by
  unfold Orders.reverseRun
  apply List.map_congr_left
  intro j _
  rw [runComplementCode_eq]
  congr 1
  apply List.ext_getElem?
  intro k
  by_cases hk : k < (o.members j).length
  · have hsplit : o.members j = (o.members j).take k ++ (o.members j)[k] :: (o.members j).drop (k + 1) := by
      rw [List.getElem_cons_drop hk, List.take_append_drop]
    have h := o.reconstruct_at_split d s hsplit
    rw [List.length_take, min_eq_left (Nat.le_of_lt hk)] at h
    rw [h, List.getElem?_map, List.getElem?_eq_getElem hk]
    rfl
  · simp [hk, reconstruct_length]

omit [CommRing R] in
theorem Orders.forwardCost (o : Orders p) :
    (o.groups.map fun j => (cost (accumulate (R := R) (o.members j))).2.1).sum =
      p.pairs.card := by
  simp only [cost_accumulate]
  exact o.totalLength

omit [CommRing R] in
theorem Orders.reverseCost (o : Orders p) :
    (o.groups.map fun j =>
      (cost (productCode (R := R) .complement 0 (o.members j).length)).2.1).sum =
      3 * p.pairs.card := by
  simp only [productCode_cost]
  rw [← o.totalLength]
  induction o.groups with
  | nil => simp
  | cons j js ih => simp [ih, Nat.mul_add]

/-- The global order is the concatenation of the individual group orders. -/
def Orders.pairOrder (o : Orders p) : List I :=
  o.groups.flatMap o.members

theorem Orders.pairOrder_length (o : Orders p) : o.pairOrder.length = p.pairs.card := by
  rw [Orders.pairOrder, List.length_flatMap, o.totalLength]

theorem Orders.pairOrder_prod (o : Orders p) (d : I → R) :
    (o.pairOrder.map d).prod = product p.pairs d := by
  rw [p.total_product, Orders.pairOrder]
  have hflat (groups : List G) :
      ((groups.flatMap o.members).map d).prod =
        (groups.map fun j => ((o.members j).map d).prod).prod := by
    induction groups with
    | nil => rfl
    | cons j js ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [hflat]
  unfold product
  rw [← o.groups_set, List.prod_toFinset _ o.groups_nodup]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  dsimp only
  rw [← o.members_set, List.prod_toFinset _ (o.members_nodup j)]

/-- Globally generated singleton inputs, keeping the execution order fixed.
The forward program can subsequently consume these reciprocals. -/
def Orders.batchAll (o : Orders p) (inverse : R → Option R) (d : I → R) :
    Option (List R × (ℕ × ℕ × ℕ)) :=
  runBatchCode inverse (o.pairOrder.map d)

theorem Orders.batchAll_spec (o : Orders p) (inverse : R → Option R) (d : I → R)
    (sound : ∀ x q, inverse x = some q → x * q = 1)
    (out : List R) (b : ℕ × ℕ × ℕ) (h : o.batchAll inverse d = some (out, b)) :
    List.Forall₂ (fun x y => x * y = 1) (o.pairOrder.map d) out ∧
      b = (0, 3 * p.pairs.card, if o.pairOrder.isEmpty then 0 else 1) := by
  rw [Orders.batchAll, runBatchCode_eq] at h
  have hc := batch_spec inverse sound _ _ _ h
  simpa [o.pairOrder_length] using hc

/-- A supplied oracle answer at the partition’s total product guarantees success. -/
theorem Orders.batchAll_succeeds (o : Orders p) (inverse : R → Option R) (d : I → R)
    (h : ∃ q, inverse (product p.pairs d) = some q) :
    ∃ result, o.batchAll inverse d = some result := by
  obtain ⟨q, hq⟩ := h
  apply runBatchCode_succeeds
  rw [o.pairOrder_prod d, hq]
  simp

end Incidence.ReciprocalPartition
