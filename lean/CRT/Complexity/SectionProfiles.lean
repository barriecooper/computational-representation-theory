module

public import CRT.Complexity.QuantitativeEscape

/-!
# What a local budget buys

A point may have several admissible witnesses on different neighbourhoods. The budget region
records where one can be chosen locally. Compactness gives a finite list of patches, leaving
their compatibility and the price of dispatch to separate arguments.
-/

@[expose] public section

namespace Incidence.WitnessClass

open Set
open scoped ENat

variable {A B : Type*} [TopologicalSpace A]
variable (C : WitnessClass A B) {U V : Set A} {f : A → B}

/-- The open region of the domain where the specified budget is available
on a neighbourhood, with witnesses drawn from the original class. -/
def budgetRegion (U : Set A) (f : A → B) (k : ℕ) : Set A :=
  {x | C.LocallyWithin U f x k}

theorem isOpen_budgetRegion (U : Set A) (f : A → B) (k : ℕ) :
    IsOpen (C.budgetRegion U f k) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨N, hN⟩
  exact Filter.mem_of_superset (N.property.1.mem_nhds N.property.2.1) fun y hy =>
    ⟨⟨N.val, N.property.1, hy, N.property.2.2⟩, hN⟩

theorem budgetRegion_subset (k : ℕ) : C.budgetRegion U f k ⊆ U :=
  fun _ ⟨N, _⟩ => N.property.2.2 N.property.2.1

/-- Membership tests the least local cost against a finite budget. An unavailable local witness
has infinite cost and belongs to none of these regions. -/
theorem budgetRegion_eq_pointCost_sublevel (U : Set A) (f : A → B) (k : ℕ) :
    C.budgetRegion U f k = {x | C.pointCost U f x ≤ (k : ℕ∞)} :=
  Set.ext fun _ => C.pointCost_le_iff.symm

theorem budgetRegion_mono (U : Set A) (f : A → B) :
    Monotone (C.budgetRegion U f) := by
  rintro k l h x ⟨N, hN⟩
  exact ⟨N, C.within_mono hN h⟩

/-- Restriction of an open domain cuts down the budget region by intersection.
Intersecting the local witness domain with the smaller domain preserves the
same admissible witness and budget. -/
theorem budgetRegion_restrict (hV : IsOpen V) (hVU : V ⊆ U) (k : ℕ) :
    C.budgetRegion V f k = V ∩ C.budgetRegion U f k := by
  ext x
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N.property.2.2 N.property.2.1,
      ⟨⟨N.val, N.property.1, N.property.2.1, N.property.2.2.trans hVU⟩, hN⟩⟩
  · rintro ⟨hx, N, hN⟩
    exact ⟨⟨N.val ∩ V, N.property.1.inter hV, ⟨N.property.2.1, hx⟩, inter_subset_right⟩,
      C.within_restrict hN inter_subset_left⟩

/-- The budget-region restriction identity preserves every finite threshold
at points retained by the open restriction. -/
theorem pointCost_restrict_open (hV : IsOpen V) (hVU : V ⊆ U) {x : A} (hx : x ∈ V) :
    C.pointCost V f x = C.pointCost U f x := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  change x ∈ {q | C.pointCost V f q ≤ (k : ENat)} ↔
    x ∈ {q | C.pointCost U f q ≤ (k : ENat)}
  rw [← C.budgetRegion_eq_pointCost_sublevel, ← C.budgetRegion_eq_pointCost_sublevel,
    C.budgetRegion_restrict hV hVU]
  exact and_iff_right hx

/-- Compact sets of points with budget k admit a finite cover by actual
budget-k witness domains. Each member has its own witness. No compatibility on
overlaps or cost of finding an applicable patch follows from compactness. -/
theorem compact_budget_cover {K : Set A} (hK : IsCompact K) (k : ℕ) :
    K ⊆ C.budgetRegion U f k ↔
      ∃ (N : ℕ) (D : Fin N → Set A), K ⊆ ⋃ j, D j ∧
        ∀ j, IsOpen (D j) ∧ D j ⊆ U ∧ C.Within (D j) f k := by
  classical
  constructor
  · intro h
    let W := {D : Set A // IsOpen D ∧ D ⊆ U ∧ C.Within D f k}
    have hc : K ⊆ ⋃ W' : W, W'.val := by
      intro x hx
      obtain ⟨V, hv⟩ := h hx
      exact mem_iUnion.mpr ⟨⟨V.val, V.property.1, V.property.2.2, hv⟩, V.property.2.1⟩
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun W' : W => W'.val)
      (fun W' => W'.property.1) hc
    let e := S.equivFin
    refine ⟨S.card, fun j => (e.symm j).val.val, ?_, fun j => (e.symm j).val.property⟩
    intro x hx
    obtain ⟨W', hx⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨hW', hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e ⟨W', hW'⟩, by simpa only [Equiv.symm_apply_apply]⟩
  · rintro ⟨N, D, hD, hs⟩ x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hD hx)
    exact ⟨⟨D j, (hs j).1, hj, (hs j).2.1⟩, (hs j).2.2⟩

end Incidence.WitnessClass
