module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Incidence

open Set
open scoped ENat

/-- The admissible class and its stored costs are fixed across domains. -/
structure WitnessClass (A B : Type*) where
  Template : Type*
  cost : Template → ℕ
  realizes : Template → Set A → (A → B) → Prop
  restrict : ∀ {t U V f}, V ⊆ U → realizes t U f → realizes t V f
  congr : ∀ {t U f g}, EqOn f g U → realizes t U f → realizes t U g

namespace WitnessClass

variable {A B : Type*} (C : WitnessClass A B)
variable {U V : Set A} {f : A → B} {n m : ℕ}

def Within (U : Set A) (f : A → B) (n : ℕ) : Prop :=
  ∃ t, C.realizes t U f ∧ C.cost t ≤ n

noncomputable def intrinsic (U : Set A) (f : A → B) : ℕ∞ :=
  ⨅ t : {t // C.realizes t U f}, (C.cost t.val : ℕ∞)

theorem within_mono (h : C.Within U f n) (hnm : n ≤ m) : C.Within U f m :=
  h.imp fun _ ht => ⟨ht.1, ht.2.trans hnm⟩

theorem within_restrict (h : C.Within U f n) (hVU : V ⊆ U) : C.Within V f n :=
  h.imp fun _ ht => ⟨C.restrict hVU ht.1, ht.2⟩

theorem intrinsic_restrict (hVU : V ⊆ U) : C.intrinsic V f ≤ C.intrinsic U f := by
  apply le_iInf
  intro t
  exact iInf_le (fun t : {t // C.realizes t V f} => (C.cost t.val : ℕ∞)) ⟨t.val, C.restrict hVU t.property⟩

theorem intrinsic_le_iff : C.intrinsic U f ≤ (n : ℕ∞) ↔ C.Within U f n := by
  constructor
  · intro h
    by_contra hnone
    have hlower : ((n + 1 : ℕ) : ℕ∞) ≤ C.intrinsic U f := by
      apply le_iInf
      intro t
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hc => hnone ⟨t.val, t.property, hc⟩)
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
    exact (not_le_of_gt hlt) (hlower.trans h)
  · rintro ⟨t, ht, hc⟩
    exact (iInf_le (fun t : {t // C.realizes t U f} => (C.cost t.val : ℕ∞)) ⟨t, ht⟩).trans
      (by exact_mod_cast hc)

theorem intrinsic_eq_top_iff : C.intrinsic U f = ⊤ ↔ ¬ ∃ t, C.realizes t U f := by
  rw [intrinsic, ENat.iInf_natCast_eq_top]
  exact ⟨fun h ⟨t, ht⟩ => h.false ⟨t, ht⟩, fun h => ⟨fun t => h ⟨t.val, t.property⟩⟩⟩

variable [TopologicalSpace A]

def Neighbourhood (U : Set A) (x : A) :=
  {V : Set A // IsOpen V ∧ x ∈ V ∧ V ⊆ U}

def LocallyWithin (U : Set A) (f : A → B) (x : A) (n : ℕ) : Prop :=
  ∃ V : Neighbourhood U x, C.Within V.val f n

noncomputable def pointCost (U : Set A) (f : A → B) (x : A) : ℕ∞ :=
  ⨅ V : Neighbourhood U x, C.intrinsic V.val f

noncomputable def localCost (U : Set A) (f : A → B) : ℕ∞ :=
  ⨆ x : U, C.pointCost U f x.val

theorem pointCost_le_iff {x : A} :
    C.pointCost U f x ≤ (n : ℕ∞) ↔ C.LocallyWithin U f x n := by
  constructor
  · intro h
    by_contra hnone
    have hlower : (n : ℕ∞) + 1 ≤ C.pointCost U f x := by
      apply le_iInf
      intro V
      exact Order.add_one_le_of_lt (lt_of_not_ge fun hV =>
        hnone ⟨V, (C.intrinsic_le_iff).mp hV⟩)
    have hlt : (n : ℕ∞) < (n : ℕ∞) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (show (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self n)
    exact (not_le_of_gt hlt) (hlower.trans h)
  · rintro ⟨V, hV⟩
    exact (iInf_le _ V).trans ((C.intrinsic_le_iff).mpr hV)

theorem localCost_le_iff :
    C.localCost U f ≤ (n : ℕ∞) ↔ ∀ x ∈ U, C.LocallyWithin U f x n := by
  rw [localCost, iSup_le_iff]
  exact ⟨fun h x hx => (C.pointCost_le_iff).mp (h ⟨x, hx⟩),
    fun h x => (C.pointCost_le_iff).mpr (h x.val x.property)⟩

theorem localCost_le_intrinsic (hU : IsOpen U) :
    C.localCost U f ≤ C.intrinsic U f :=
  iSup_le fun x => iInf_le (fun N : Neighbourhood U x.val => C.intrinsic N.val f) ⟨U, hU, x.property, Subset.rfl⟩

theorem localCost_le_of_cover {ι : Type*} (D : ι → Set A)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, D i ⊆ U)
    (hc : ∀ x ∈ U, ∃ i, x ∈ D i) (hw : ∀ i, C.Within (D i) f n) :
    C.localCost U f ≤ (n : ℕ∞) := by
  apply (C.localCost_le_iff).mpr
  intro x hx
  obtain ⟨i, hi⟩ := hc x hx
  exact ⟨⟨D i, ho i, hi, hs i⟩, hw i⟩

theorem finite_cover_uniform {ι : Type*} (I : Finset ι) (D : ι → Set A) (budget : ι → ℕ)
    (ho : ∀ i ∈ I, IsOpen (D i)) (hs : ∀ i ∈ I, D i ⊆ U)
    (hc : ∀ x ∈ U, ∃ i ∈ I, x ∈ D i)
    (hw : ∀ i ∈ I, C.Within (D i) f (budget i)) :
    C.localCost U f ≤ (I.sup budget : ℕ) := by
  apply (C.localCost_le_iff).mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := hc x hx
  exact ⟨⟨D i, ho i hi, hxi, hs i hi⟩, C.within_mono (hw i hi) (Finset.le_sup hi)⟩

theorem pointCost_ne_top_iff {x : A} :
    C.pointCost U f x ≠ ⊤ ↔ ∃ n, C.LocallyWithin U f x n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
    exact ⟨n, C.pointCost_le_iff.mp hn.ge⟩
  · rintro ⟨n, hn⟩ he
    have h := C.pointCost_le_iff.mpr hn
    simp [he] at h

end WitnessClass
end Incidence
