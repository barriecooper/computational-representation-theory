module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Buying scalar tests on a hidden subspace

Take the domain to be the old radical, or a selected subspace of it.
Every label supplies one linear effect on this domain. Installation costs
add across distinct labels. All installed effects may then be read together
and their values linearly recombined for free. The general service criterion
only needs the installed family to be finite. A finite menu also guarantees
an attained optimum, even with repeated effects and zero prices.
-/

@[expose] public section
namespace Incidence.Diagrams.Installation

open Submodule Module
variable {k Z J : Type} [Field k] [AddCommGroup Z] [Module k Z]
  (f : J → Dual k Z) (price : J → ℕ)

/-- The bill for one jointly accessible family, independent of call count. -/
def bill (s : Finset J) : ℕ := ∑ j ∈ s, price j

/-- Two states with equal installed readings must have equal full transcripts. -/
def Serves (s : Finset J) : Prop :=
  ∀ x y : Z, (∀ j ∈ s, f j x = f j y) → ∀ j, f j x = f j y

/-- Service means exactly that each omitted row is in the purchased span. -/
theorem serves_iff (s : Finset J) :
    Serves f s ↔ span k (f '' (s : Set J)) = span k (Set.range f) := by
  constructor
  · intro h
    refine le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [Set.image_eq_range]
    apply mem_span_of_iInf_ker_le_ker
    intro z hz
    rw [LinearMap.mem_ker, ← (f j).map_zero]
    apply h
    intro i hi
    rw [map_zero]
    exact (mem_iInf _).mp hz ⟨i, hi⟩
  · intro h x y he j
    have hj : f j ∈ span k (f '' (s : Set J)) := by
      rw [h]
      exact subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun k).mp hj
    rw [← hc]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (he i i.property)

/-- Simultaneous recovery is executable by a fixed linear decoder per row. -/
theorem decode {s : Finset J} (h : Serves f s) (j : J) :
    ∃ c : s → k, ∀ z : Z, ∑ i : s, c i * f i z = f j z := by
  have hj : f j ∈ span k (f '' (s : Set J)) := by
    rw [(serves_iff f s).mp h]
    exact subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun k).mp hj
  refine ⟨c, fun z => ?_⟩
  rw [← hc]
  simp [LinearMap.sum_apply]

/-- Installing any number of labels can expose a specified state within a
budget exactly when a single affordable reading is nonzero there. -/
theorem exposure (z : Z) (b : ℕ) :
    (∃ s, bill price s ≤ b ∧ ∃ j ∈ s, f j z ≠ 0) ↔
      ∃ j, price j ≤ b ∧ f j z ≠ 0 := by
  constructor
  · rintro ⟨s, hb, j, hj, hn⟩
    exact ⟨j, (Finset.single_le_sum (f := price) (fun _ _ => Nat.zero_le _) hj).trans hb, hn⟩
  · rintro ⟨j, hj, hn⟩
    exact ⟨{j}, by simpa [bill], j, Finset.mem_singleton_self _, hn⟩

/-- A basis of the response space, retaining the actual labels and prices. -/
def BasisMenu (s : Finset J) : Prop :=
  LinearIndepOn k f (s : Set J) ∧ span k (f '' (s : Set J)) = span k (Set.range f)

/-- Every successful installation contains a successful basis at no greater price. -/
theorem thin {s : Finset J} (h : Serves f s) :
    ∃ t ⊆ s, BasisMenu f t ∧ bill price t ≤ bill price s := by
  classical
  obtain ⟨t, ht, _, hs, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k f) (Set.empty_subset (s : Set J))
  let _ : Fintype t := (s.finite_toSet.subset ht).fintype
  have sub : t.toFinset ⊆ s := by simpa only [← Finset.coe_subset, Set.coe_toFinset]
  refine ⟨_, sub, ?_, Finset.sum_le_sum_of_subset sub⟩
  rw [BasisMenu, Set.coe_toFinset, ← (serves_iff f s).mp h]
  exact ⟨hi, le_antisymm (span_mono (Set.image_mono ht)) (span_le.mpr hs)⟩

/-- For a finite menu one minimum-price basis realises the sharp service
threshold simultaneously for all budgets. -/
theorem optimum [Fintype J] :
    ∃ t, BasisMenu f t ∧ ∀ b, (∃ s, bill price s ≤ b ∧ Serves f s) ↔ bill price t ≤ b := by
  classical
  let good := Finset.univ.filter (Serves f)
  have mem (s : Finset J) : s ∈ good ↔ Serves f s := by simp [good]
  have feasible : good.Nonempty :=
    ⟨Finset.univ, (mem _).mpr fun x y h j => h j (Finset.mem_univ _)⟩
  obtain ⟨s, hs, best⟩ := good.exists_min_image (bill price) feasible
  obtain ⟨t, _, ht, hb⟩ := thin f price ((mem s).mp hs)
  refine ⟨t, ht, fun b => ⟨?_, fun h => ⟨t, h, (serves_iff f t).mpr ht.2⟩⟩⟩
  rintro ⟨u, hu, h⟩
  exact hb.trans ((best u ((mem u).mpr h)).trans hu)

end Incidence.Diagrams.Installation
