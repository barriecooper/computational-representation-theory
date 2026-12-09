module

public import CRT.Transformations.Reciprocal.Residual
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.ReciprocalPartition

open scoped BigOperators

variable {I G R S : Type*} [DecidableEq I] [CommRing R] [CommRing S]

theorem Partition.disjoint_members (p : Partition I G) :
    (p.groups : Set G).PairwiseDisjoint p.members := by
  intro j hj k hk hjk
  change Disjoint (p.members j) (p.members k)
  rw [Finset.disjoint_left]
  intro i hij hik
  obtain ⟨l, _, hl⟩ := (p.unique i).mp (p.covers j hj hij)
  exact hjk ((hl j ⟨hj, hij⟩).trans (hl k ⟨hk, hik⟩).symm)

theorem Partition.union_members (p : Partition I G) : p.groups.biUnion p.members = p.pairs := by
  ext i
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨j, hj, hi⟩ => p.covers j hj hi,
    fun hi => (p.unique i).mp hi |>.exists⟩

theorem Partition.sum_card_members (p : Partition I G) :
    ∑ j ∈ p.groups, (p.members j).card = p.pairs.card := by
  rw [← Finset.card_biUnion p.disjoint_members, p.union_members]

theorem Partition.total_product (p : Partition I G) (d : I → R) :
    product p.pairs d = product p.groups (fun j => product (p.members j) d) := by
  unfold product
  rw [← Finset.prod_biUnion p.disjoint_members, p.union_members]

omit [DecidableEq I] in
/-- A base valuation extends to the determinant localization exactly when
each active determinant is a unit. The extension is unique. -/
theorem localization_extension (A : Finset I) (d : I → R) (f : R →+* S) :
    (∃! g : Localization.Away (product A d) →+* S,
        g.comp (algebraMap R (Localization.Away (product A d))) = f) ↔
      ∀ i ∈ A, IsUnit (f (d i)) := by
  have hmap : f (product A d) = product A (fun i => f (d i)) := map_prod f d A
  constructor
  · rintro ⟨g, hg, _⟩
    apply (unit_product_iff A (fun i => f (d i))).mp
    rw [← hmap, ← hg]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (product A d))
      (product A d)).map g
  · intro h
    have hu : IsUnit (f (product A d)) := hmap.symm ▸ (unit_product_iff _ _).mpr h
    refine ⟨IsLocalization.Away.lift _ hu, IsLocalization.Away.lift_comp _ hu, ?_⟩
    intro g hg
    apply IsLocalization.ringHom_ext (Submonoid.powers (product A d))
    rw [IsLocalization.Away.lift_comp, hg]

omit [DecidableEq I] in
/-- A compatible base valuation determines a unique reciprocal graph.
This uses only the coordinates in the active family. -/
theorem reciprocal_graph_extension (A : Finset I) (d : I → S) :
    (∃! r : {i // i ∈ A} → S, ∀ i, d i.val * r i = 1) ↔
      IsUnit (product A d) := by
  rw [unit_product_iff]
  constructor
  · rintro ⟨r, hr, _⟩ i hi
    exact ⟨⟨d i, r ⟨i, hi⟩, hr ⟨i, hi⟩, by simpa [mul_comm] using hr ⟨i, hi⟩⟩, rfl⟩
  · intro h
    classical
    let q (i : {i // i ∈ A}) : S := ↑((h i.val i.property).unit⁻¹)
    have hq (i : {i // i ∈ A}) : d i.val * q i = 1 := by
      rw [← (h i.val i.property).unit_spec]
      exact Units.mul_inv _
    refine ⟨q, hq, fun r hr => ?_⟩
    funext i
    calc
      r i = r i * (d i.val * q i) := by rw [hq, mul_one]
      _ = q i * (d i.val * r i) := by ring
      _ = q i := by rw [hr, mul_one]

omit [DecidableEq I] in
theorem reciprocal_row_scale (d inverse r : S) (h : d * inverse = 1) :
    residual d r = d * (r - inverse) ∧ inverse * residual d r = r - inverse := by
  unfold residual
  rw [mul_sub, h, mul_sub, show inverse * (d * r) = d * inverse * r by ring, h, one_mul, mul_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq I] in
/-- The localized forward overlap row change and its inverse keep the
singleton residual rows as the common coordinates. -/
theorem forward_overlap_row_inverse (A : Finset I) (d r : I → R) (s q : R)
    (hq : q * product A d = 1) :
    let T := product A (fun i => 1 + residual (d i) (r i)) - 1
    q * (residual (product A d) s - T) = s - forward A r := by
  dsimp only
  rw [(forward_rows A d r s).1, add_sub_cancel_right, ← mul_assoc, hq, one_mul]

/-- The localized reverse overlap row change and its inverse keep the group
residual as the common coordinate. -/
theorem reverse_overlap_row_inverse (A : Finset I) (d r : I → R) (s q : R)
    {i : I} (hi : i ∈ A) (hq : q * d i = 1) :
    q * (residual (d i) (r i) - residual (product A d) s) =
      r i - reverse A d s i := by
  rw [(reverse_rows A d r s hi).1, add_sub_cancel_right, ← mul_assoc, hq, one_mul]

/-- Singleton and grouped graph lifts of a base valuation both represent the
same localization lift. This formulation applies before imposing the pair
rows or after taking their quotient in the coefficient ring. -/
theorem Partition.localization_graphs (p : Partition I G) (d : I → R) (f : R →+* S) :
    let L := Localization.Away (product p.pairs d)
    let h := ∃! g : L →+* S, g.comp (algebraMap R L) = f
    (h ↔ ∃! r : {i // i ∈ p.pairs} → S, ∀ i, f (d i.val) * r i = 1) ∧
    (h ↔ ∃! s : {j // j ∈ p.groups} → S,
      ∀ j, f (product (p.members j.val) d) * s j = 1) := by
  dsimp only
  rw [localization_extension,
    reciprocal_graph_extension p.pairs (fun i => f (d i)),
    reciprocal_graph_extension p.groups (fun j => f (product (p.members j) d))]
  have h : product p.pairs (fun i => f (d i)) =
      product p.groups (fun j => f (product (p.members j) d)) := by
    rw [p.total_product]
    apply Finset.prod_congr rfl
    intro j _
    exact (map_prod f d (p.members j)).symm
  rw [← h, unit_product_iff]
  simp

/-- Three presentations of the same overlap ideal in a single ambient ring.
The two families of graph rows use both sets of reciprocal coordinates. -/
theorem overlap_ideals (p : Partition I G) (group : I → G)
    (hg : ∀ i ∈ p.pairs, group i ∈ p.groups ∧ i ∈ p.members (group i))
    (d r : I → R) (s : G → R) (F : Set R) :
    let e := fun i => residual (d i) (r i)
    let g := fun j => residual (product (p.members j) d) (s j)
    let a := fun j => s j - forward (p.members j) r
    let b := fun i => r i - reverse (p.members (group i)) d (s (group i)) i
    let J := fun (u v : Set R) => Ideal.span (F ∪ u ∪ v)
    J (e '' ↑p.pairs) (a '' ↑p.groups) = J (e '' ↑p.pairs) (g '' ↑p.groups) ∧
      J (g '' ↑p.groups) (b '' ↑p.pairs) = J (e '' ↑p.pairs) (g '' ↑p.groups) := by
  dsimp only
  let e := fun i => residual (d i) (r i)
  let g := fun j => residual (product (p.members j) d) (s j)
  let a := fun j => s j - forward (p.members j) r
  let b := fun i => r i - reverse (p.members (group i)) d (s (group i)) i
  let J := fun (u v : Set R) => Ideal.span (F ∪ u ∪ v)
  change J (e '' ↑p.pairs) (a '' ↑p.groups) = J (e '' ↑p.pairs) (g '' ↑p.groups) ∧
    J (g '' ↑p.groups) (b '' ↑p.pairs) = J (e '' ↑p.pairs) (g '' ↑p.groups)
  have left {u v : Set R} {x : R} (hx : x ∈ u) : x ∈ J u v :=
    Ideal.subset_span (Or.inl (Or.inr hx))
  have right {u v : Set R} {x : R} (hx : x ∈ v) : x ∈ J u v :=
    Ideal.subset_span (Or.inr hx)
  have le {u v : Set R} {K : Ideal R} (hF : F ⊆ K) (hu : u ⊆ K) (hv : v ⊆ K) :
      J u v ≤ K := Ideal.span_le.mpr (Set.union_subset (Set.union_subset hF hu) hv)
  have base {u v : Set R} : F ⊆ J u v := fun _ h => Ideal.subset_span (Or.inl (Or.inl h))
  constructor
  · apply le_antisymm
    · apply le base (fun _ h => left h)
      rintro _ ⟨j, hj, rfl⟩
      unfold a
      rw [(forward_rows (p.members j) d r (s j)).2]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (right ⟨j, hj, rfl⟩))
        (Ideal.mul_mem_left _ _ (product_sub_one_mem _ e _ fun i hi =>
          left ⟨i, p.covers _ hj hi, rfl⟩))
    · apply le base (fun _ h => left h)
      rintro _ ⟨j, hj, rfl⟩
      unfold g
      rw [(forward_rows (p.members j) d r (s j)).1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (right ⟨j, hj, rfl⟩))
        (product_sub_one_mem _ e _ fun i hi => left ⟨i, p.covers _ hj hi, rfl⟩)
  · apply le_antisymm
    · apply le base (fun _ h => right h)
      rintro _ ⟨i, hi, rfl⟩
      unfold b
      rw [(reverse_rows _ d r _ (hg i hi).2).2]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (left ⟨i, hi, rfl⟩))
        (Ideal.mul_mem_left _ _ (right ⟨group i, (hg i hi).1, rfl⟩))
    · apply le base _ (fun _ h => left h)
      rintro _ ⟨i, hi, rfl⟩
      unfold e
      rw [(reverse_rows _ d r _ (hg i hi).2).1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (right ⟨i, hi, rfl⟩))
        (left ⟨group i, (hg i hi).1, rfl⟩)

end Incidence.ReciprocalPartition
