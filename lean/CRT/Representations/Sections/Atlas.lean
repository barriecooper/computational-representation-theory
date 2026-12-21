module

public import CRT.Complexity.SectionProfiles
public import CRT.Representations.Sections.Cover

/-!
# Templates on input patches

Each patch chooses a template and supplies a realisation proof. Start
with `Atlas.refine` to inherit parent templates. This cover concerns
requests and does not divide the sites inside a template.
-/

@[expose] public section

namespace Incidence.WitnessClass

open Set
open scoped ENat

variable {A B : Type*} (C : WitnessClass A B) {D E : Set A} {f : A → B}

/-- The template at each patch is selected data. Realization uses the predicate
of the given class, and may hide further internal witness data. -/
structure Atlas (ι : Type*) (D : Set A) (f : A → B) where
  patch : ι → Set A
  subset : ∀ j, patch j ⊆ D
  cover : ∀ x ∈ D, ∃ j, x ∈ patch j
  template : ι → C.Template
  realizes : ∀ j, C.realizes (template j) (patch j) f

namespace Atlas

variable {C} {ι κ : Type*}

/-- Intersect all patches with a smaller input domain, retaining empty patches. -/
def restrict (a : C.Atlas ι D f) (h : E ⊆ D) : C.Atlas ι E f where
  patch j := a.patch j ∩ E
  subset _ := inter_subset_right
  cover x hx := let ⟨j, hj⟩ := a.cover x (h hx); ⟨j, hj, hx⟩
  template := a.template
  realizes j := C.restrict inter_subset_left (a.realizes j)

/-- Use the covering child patches with the template specified by their parent. -/
def refine (a : C.Atlas ι D f) (p : κ → Set A) (parent : κ → ι)
    (sub : ∀ j, p j ⊆ a.patch (parent j)) (cover : ∀ x ∈ D, ∃ j, x ∈ p j) :
    C.Atlas κ D f :=
  ⟨p, fun j => (sub j).trans (a.subset (parent j)), cover, a.template ∘ parent,
    fun j => C.restrict (sub j) (a.realizes (parent j))⟩

/-- The two refinements use the same intersection patches and retain their own
parent templates. -/
def refineBy (a : C.Atlas ι D f) (b : C.Atlas κ D f) : C.Atlas (ι × κ) D f :=
  a.refine (fun j => a.patch j.1 ∩ b.patch j.2) Prod.fst (fun _ => inter_subset_left)
    (fun x hx => by
      obtain ⟨i, hi⟩ := a.cover x hx
      obtain ⟨j, hj⟩ := b.cover x hx
      exact ⟨(i, j), hi, hj⟩)

/-- Pruning changes the index type. In contrast, restricting the domain
keeps all chart indices, even when some restricted patches are empty. -/
def pruneEmpty (a : C.Atlas ι D f) : C.Atlas {j // (a.patch j).Nonempty} D f :=
  a.refine (fun j => a.patch j.val) Subtype.val (fun _ => Subset.rfl)
    (fun x hx => by
      obtain ⟨j, hj⟩ := a.cover x hx
      exact ⟨⟨j, x, hj⟩, hj⟩)

def singleton {t : C.Template} (h : C.realizes t D f) : C.Atlas Unit D f :=
  ⟨fun _ => D, fun _ => Subset.rfl, fun _ hx => ⟨(), hx⟩, fun _ => t, fun _ => h⟩

def empty : C.Atlas (Fin 0) (∅ : Set A) f :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun _ hx => hx.elim, fun j => j.elim0,
    fun j => j.elim0⟩

def chartCount [Fintype ι] (_ : C.Atlas ι D f) : ℕ := Fintype.card ι

/-- Stored chart descriptions are charged once per index. A supplied shared
template table is required to justify a different storage charge. -/
noncomputable def storage [Fintype ι] (a : C.Atlas ι D f) : ℕ :=
  ∑ j, C.cost (a.template j)

noncomputable def maxChart [Fintype ι] (a : C.Atlas ι D f) : ℕ :=
  Finset.univ.sup (C.cost ∘ a.template)

theorem maxChart_le_iff [Fintype ι] (a : C.Atlas ι D f) (k : ℕ) :
    a.maxChart ≤ k ↔ ∀ j, C.cost (a.template j) ≤ k := by
  simp [maxChart, Finset.sup_le_iff]

theorem storage_le [Fintype ι] (a : C.Atlas ι D f) :
    a.storage ≤ a.chartCount * a.maxChart := by
  classical
  unfold storage chartCount
  calc
    _ ≤ ∑ _ : ι, a.maxChart :=
      Finset.sum_le_sum fun j _ => (a.maxChart_le_iff _).mp le_rfl j
    _ = _ := by simp

theorem maxChart_le_storage [Fintype ι] (a : C.Atlas ι D f) :
    a.maxChart ≤ a.storage := by
  classical
  apply (a.maxChart_le_iff _).mpr
  intro j
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (C.cost (a.template i))) (Finset.mem_univ j)

theorem restrict_count [Fintype ι] (a : C.Atlas ι D f) (h : E ⊆ D) :
    (a.restrict h).chartCount = a.chartCount := rfl

theorem pruneEmpty_count_le [Fintype ι] (a : C.Atlas ι D f)
    [Fintype {j // (a.patch j).Nonempty}] : a.pruneEmpty.chartCount ≤ a.chartCount :=
  Fintype.card_subtype_le _

theorem refineBy_count [Fintype ι] [Fintype κ] (a : C.Atlas ι D f) (b : C.Atlas κ D f) :
    (a.refineBy b).chartCount = a.chartCount * b.chartCount :=
  Fintype.card_prod ..

theorem refineBy_storage [Fintype ι] [Fintype κ] (a : C.Atlas ι D f) (b : C.Atlas κ D f) :
    (a.refineBy b).storage = a.storage * b.chartCount := by
  classical
  simp [storage, chartCount, refineBy, refine, Fintype.sum_prod_type, Finset.sum_mul,
    Nat.mul_comm]

theorem refineBy_max [Fintype ι] [Fintype κ] (a : C.Atlas ι D f) (b : C.Atlas κ D f) :
    (a.refineBy b).maxChart ≤ a.maxChart :=
  ((a.refineBy b).maxChart_le_iff _).mpr fun j => (a.maxChart_le_iff _).mp le_rfl j.1

end Atlas

variable [TopologicalSpace A]

def OpenAtlasWithin (D : Set A) (f : A → B) (k : ℕ) : Prop :=
  ∃ a : C.Atlas D D f, ∀ j, IsOpen (a.patch j) ∧ C.cost (a.template j) ≤ k

def FiniteOpenAtlasWithin (D : Set A) (f : A → B) (k : ℕ) : Prop :=
  ∃ n, ∃ a : C.Atlas (Fin n) D f, (∀ j, IsOpen (a.patch j)) ∧ a.maxChart ≤ k

theorem openAtlasWithin_iff_localCost (k : ℕ) :
    C.OpenAtlasWithin D f k ↔ C.localCost D f ≤ (k : ℕ∞) := by
  constructor
  · rintro ⟨a, h⟩
    exact C.localCost_le_of_cover _ (fun j => (h j).1) a.subset a.cover
      (fun j => ⟨a.template j, a.realizes j, (h j).2⟩)
  · intro h
    have he (x : D) := (C.localCost_le_iff.mp h) x.val x.property
    choose V t ht hcost using he
    exact ⟨⟨fun x => (V x).val, fun x => (V x).property.2.2,
      fun x hx => ⟨⟨x,hx⟩, (V ⟨x,hx⟩).property.2.1⟩, t, ht⟩,
      fun x => ⟨(V x).property.1, hcost x⟩⟩

theorem arbitrary_open_cover_budget {ι : Type*} (a : C.Atlas ι D f) (k : ℕ)
    (h : ∀ j, IsOpen (a.patch j) ∧ C.cost (a.template j) ≤ k) :
    C.OpenAtlasWithin D f k :=
  (C.openAtlasWithin_iff_localCost k).mpr
    (C.localCost_le_of_cover _ (fun j => (h j).1) a.subset a.cover
      (fun j => ⟨a.template j, a.realizes j, (h j).2⟩))

theorem finiteOpenAtlasWithin_localCost (k : ℕ) (h : C.FiniteOpenAtlasWithin D f k) :
    C.localCost D f ≤ (k : ℕ∞) := by
  obtain ⟨_, a, ho, hb⟩ := h
  exact (C.openAtlasWithin_iff_localCost k).mp
    (C.arbitrary_open_cover_budget a k (fun j => ⟨ho j, (a.maxChart_le_iff k).mp hb j⟩))

/-- A compact subset has a finite atlas with patches relatively open in the
subset, using restrictions of the actual ambient budget witnesses. -/
theorem relative_atlas_of_compact {K : Set A} (hK : IsCompact K) (k : ℕ)
    (h : K ⊆ C.budgetRegion D f k) :
    ∃ n, ∃ a : C.Atlas (Fin n) K f,
      (∀ j, ∃ U : Set A, IsOpen U ∧ U ⊆ D ∧ a.patch j = U ∩ K) ∧ a.maxChart ≤ k := by
  obtain ⟨n, p, hp, hs⟩ := (C.compact_budget_cover hK k).mp h
  choose t ht hc using fun j => (hs j).2.2
  let a : C.Atlas (Fin n) K f :=
    ⟨fun j => p j ∩ K, fun _ => inter_subset_right,
      fun x hx => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hp hx)
        exact ⟨j, hj, hx⟩,
      t, fun j => C.restrict inter_subset_left (ht j)⟩
  exact ⟨n, a, fun j => ⟨p j, (hs j).1, (hs j).2.1, rfl⟩, (a.maxChart_le_iff k).mpr hc⟩

theorem finiteOpenAtlasWithin_compact_iff (hD : IsCompact D) (k : ℕ) :
    C.FiniteOpenAtlasWithin D f k ↔ C.localCost D f ≤ (k : ℕ∞) := by
  refine ⟨C.finiteOpenAtlasWithin_localCost k, fun h => ?_⟩
  have hh : D ⊆ C.budgetRegion D f k := fun x hx => C.localCost_le_iff.mp h x hx
  obtain ⟨n, p, hp, hs⟩ := (C.compact_budget_cover hD k).mp hh
  choose t ht hc using fun j => (hs j).2.2
  let a : C.Atlas (Fin n) D f :=
    ⟨p, fun j => (hs j).2.1, fun _ hx => mem_iUnion.mp (hp hx), t, ht⟩
  exact ⟨n, a, fun j => (hs j).1, (a.maxChart_le_iff k).mpr hc⟩

/-- The unrestricted open-atlas optimum. The correspondence with localCost
gives a size-independent characterization, including at infinity. -/
noncomputable def openAtlasCost (D : Set A) (f : A → B) : ℕ∞ :=
  ⨅ k : {k // C.OpenAtlasWithin D f k}, (k.val : ℕ∞)

noncomputable def finiteOpenAtlasCost (D : Set A) (f : A → B) : ℕ∞ :=
  ⨅ k : {k // C.FiniteOpenAtlasWithin D f k}, (k.val : ℕ∞)

private theorem inf_budget_le_iff {P : ℕ → Prop} (hm : Monotone P) (k : ℕ) :
    (⨅ n : {n // P n}, (n.val : ℕ∞)) ≤ (k : ℕ∞) ↔ P k := by
  constructor
  · intro h
    by_contra hn
    have hl : ((k+1 : ℕ) : ℕ∞) ≤ ⨅ n : {n // P n}, (n.val : ℕ∞) := by
      apply le_iInf
      intro n
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun he => hn (hm he n.property))
    exact (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k))) (hl.trans h)
  · exact fun h => iInf_le (fun n : {n // P n} => (n.val : ℕ∞)) ⟨k,h⟩

theorem finiteOpenAtlasCost_le_iff (k : ℕ) :
    C.finiteOpenAtlasCost D f ≤ (k : ℕ∞) ↔ C.FiniteOpenAtlasWithin D f k :=
  inf_budget_le_iff (fun _ _ h => fun ⟨n, a, ho, ha⟩ => ⟨n,a,ho,ha.trans h⟩) k

theorem openAtlasCost_eq_localCost :
    C.openAtlasCost D f = C.localCost D f := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  change C.openAtlasCost D f ≤ (k : ℕ∞) ↔ C.localCost D f ≤ (k : ℕ∞)
  exact (inf_budget_le_iff (fun _ _ h => fun ⟨a, ha⟩ =>
    ⟨a, fun j => ⟨(ha j).1,(ha j).2.trans h⟩⟩) k).trans (C.openAtlasWithin_iff_localCost k)

theorem finiteOpenAtlasCost_eq_localCost (hD : IsCompact D) :
    C.finiteOpenAtlasCost D f = C.localCost D f := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  exact (C.finiteOpenAtlasCost_le_iff k).trans (C.finiteOpenAtlasWithin_compact_iff hD k)

theorem finiteOpenAtlasCost_eq_top_iff :
    C.finiteOpenAtlasCost D f = ⊤ ↔ ¬ ∃ k, C.FiniteOpenAtlasWithin D f k := by
  rw [finiteOpenAtlasCost, ENat.iInf_natCast_eq_top]
  exact ⟨fun h ⟨k,hk⟩ => h.false ⟨k,hk⟩, fun h => ⟨fun k => h ⟨k.val,k.property⟩⟩⟩

theorem finiteOpenAtlasCost_empty (f : A → B) :
    C.finiteOpenAtlasCost ∅ f = 0 := by
  apply le_antisymm _ bot_le
  change C.finiteOpenAtlasCost ∅ f ≤ ((0 : ℕ) : ℕ∞)
  exact (C.finiteOpenAtlasCost_le_iff 0).mpr ⟨0, Atlas.empty, fun j => j.elim0, by
    apply (Atlas.maxChart_le_iff _ _).mpr
    exact fun j => j.elim0⟩

theorem finiteOpenAtlasCost_attains (k : ℕ) (h : C.finiteOpenAtlasCost D f = (k : ℕ∞)) :
    ∃ n, ∃ a : C.Atlas (Fin n) D f, (∀ j, IsOpen (a.patch j)) ∧ a.maxChart = k := by
  obtain ⟨n,a,ho,ha⟩ := (C.finiteOpenAtlasCost_le_iff k).mp h.le
  have he := (C.finiteOpenAtlasCost_le_iff a.maxChart).mpr ⟨n,a,ho,le_rfl⟩
  rw [h] at he
  exact ⟨n,a,ho,le_antisymm ha (ENat.natCast_le_natCast.mp he)⟩

theorem finiteOpenAtlasWithin_of_within (hD : IsOpen D) {k : ℕ} (h : C.Within D f k) :
    C.FiniteOpenAtlasWithin D f k := by
  obtain ⟨t, ht, hk⟩ := h
  let a : C.Atlas (Fin 1) D f :=
    ⟨fun _ => D, fun _ => Subset.rfl, fun _ hx => ⟨0, hx⟩, fun _ => t, fun _ => ht⟩
  exact ⟨1, a, fun _ => hD, (a.maxChart_le_iff k).mpr fun _ => hk⟩

/-- Same-task tail comparison. Each inclusion follows from a witness map.
No exhaustion hypothesis is needed. -/
theorem atlas_filtrationLocus_subset {T F : Type*} [TopologicalSpace F]
    (D : T → Set A) (f : T → A → B) (ho : ∀ t, IsOpen (D t)) (i : T → F) :
    let single := fun k => {t | C.Within (D t) (f t) k}
    let finiteAtlas := fun k => {t | C.FiniteOpenAtlasWithin (D t) (f t) k}
    let localAtlas := fun k => {t | C.OpenAtlasWithin (D t) (f t) k}
    CRT.Escape.filtrationLocus i localAtlas ⊆ CRT.Escape.filtrationLocus i finiteAtlas ∧
      CRT.Escape.filtrationLocus i finiteAtlas ⊆ CRT.Escape.filtrationLocus i single := by
  dsimp only
  constructor <;> intro p hp <;> apply mem_iInter.mpr <;> intro k
  · exact closure_mono (image_mono (compl_subset_compl.mpr fun t h =>
      (C.openAtlasWithin_iff_localCost k).mpr (C.finiteOpenAtlasWithin_localCost k h)))
      (mem_iInter.mp hp k)
  · exact closure_mono (image_mono (compl_subset_compl.mpr fun t h =>
      C.finiteOpenAtlasWithin_of_within (ho t) h)) (mem_iInter.mp hp k)

end Incidence.WitnessClass

namespace Incidence.BoundarySpan

open Set

variable {A B ι : Type*} (S : BoundarySpan A B) (P : ι → Set A)

/-- Selected internal sections, with equality required only after readout. -/
def ObservableFamily :=
  {s : ∀ j, S.On (P j) // ∀ i j (x : A) (hi : x ∈ P i) (hj : x ∈ P j),
    (s i).observe ⟨x,hi⟩ = (s j).observe ⟨x,hj⟩}

def ObservableFamily.refine {κ : Type*} (a : S.ObservableFamily P) (Q : κ → Set A)
    (parent : κ → ι) (sub : ∀ j, Q j ⊆ P (parent j)) : S.ObservableFamily Q :=
  ⟨fun j => S.restrictOn (sub j) (a.val (parent j)),
    fun i j x hi hj => a.property (parent i) (parent j) x (sub i hi) (sub j hj)⟩

def CoverFamily.toObservable (a : S.CoverFamily P) : S.ObservableFamily P :=
  ⟨a.val, fun i j x hi hj => congrArg S.output (a.property i j x hi hj)⟩

def readoutSpan (A B : Type*) : BoundarySpan A B := ⟨A × B, Prod.fst, Prod.snd⟩

def ObservableFamily.readouts (a : S.ObservableFamily P) : (readoutSpan A B).CoverFamily P :=
  ⟨fun j => ⟨fun x => (x.val, (a.val j).observe x), rfl⟩,
    fun i j x hi hj => Prod.ext rfl (a.property i j x hi hj)⟩

/-- The patched output is total on the union. It does not select internal
states in S. -/
noncomputable def ObservableFamily.total (a : S.ObservableFamily P) : (⋃ j, P j) → B :=
  ((readoutSpan A B).assemble P (a.readouts S P)).observe

theorem ObservableFamily.total_patch (a : S.ObservableFamily P) (j : ι) (x : P j) :
    a.total S P ⟨x.val, mem_iUnion.mpr ⟨j,x.property⟩⟩ = (a.val j).observe x :=
  congrFun (congrArg Section.observe
    ((readoutSpan A B).restrictOn_assemble P (a.readouts S P) j)) x

theorem ObservableFamily.total_unique (a : S.ObservableFamily P) (out : (⋃ j, P j) → B)
    (h : ∀ j (x : P j), out ⟨x.val, mem_iUnion.mpr ⟨j,x.property⟩⟩ = (a.val j).observe x) :
    out = a.total S P := by
  funext x
  obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
  exact (h j ⟨x.val,hj⟩).trans (a.total_patch S P j ⟨x.val,hj⟩).symm

theorem ObservableFamily.refine_total {κ : Type*} (a : S.ObservableFamily P)
    (Q : κ → Set A) (parent : κ → ι) (sub : ∀ j, Q j ⊆ P (parent j))
    (x : ⋃ j, Q j) :
    (a.refine S P Q parent sub).total S Q x =
      a.total S P ⟨x.val, (iUnion_subset fun j => (sub j).trans (subset_iUnion P _)) x.property⟩ := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
  exact ((a.refine S P Q parent sub).total_patch S Q j ⟨x.val, hj⟩).trans
    (a.total_patch S P (parent j) ⟨x.val, sub j hj⟩).symm

theorem CoverFamily.observe_assemble_eq_total (a : S.CoverFamily P) :
    (S.assemble P a).observe = (a.toObservable S P).total S P :=
  (a.toObservable S P).total_unique S P _ fun j x =>
    congrFun (congrArg Section.observe (S.restrictOn_assemble P a j)) x

end Incidence.BoundarySpan
