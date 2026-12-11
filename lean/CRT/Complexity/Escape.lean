module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace CRT.Escape

open Set

variable {X Y F G : Type*} [TopologicalSpace F] [TopologicalSpace G]

def tail (r : X → ℕ) (k : ℕ) : Set X := {x | k < r x}

def closedTail (i : X → F) (r : X → ℕ) (k : ℕ) : Set F :=
  closure (i '' tail r k)

def locus (i : X → F) (r : X → ℕ) : Set F := ⋂ k, closedTail i r k

def Bounded (r : X → ℕ) : Prop := ∃ k, ∀ x, r x ≤ k

theorem closedTail_antitone (i : X → F) (r : X → ℕ) : Antitone (closedTail i r) :=
  fun _ _ h => closure_mono (image_mono (fun _ hx => h.trans_lt hx))

theorem isClosed_closedTail (i : X → F) (r : X → ℕ) (k : ℕ) :
    IsClosed (closedTail i r k) := isClosed_closure

theorem isClosed_locus (i : X → F) (r : X → ℕ) : IsClosed (locus i r) :=
  isClosed_iInter (isClosed_closedTail i r)

theorem mem_closedTail_iff (i : X → F) (r : X → ℕ) (k : ℕ) (p : F) :
    p ∈ closedTail i r k ↔ ∀ V : Set F, IsOpen V → p ∈ V →
      ∃ x, i x ∈ V ∧ k < r x := by
  rw [closedTail, mem_closure_iff]
  constructor
  · intro h V hV hp
    obtain ⟨_, hy, x, hx, rfl⟩ := h V hV hp
    exact ⟨x, hy, hx⟩
  · intro h V hV hp
    obtain ⟨x, hx, hr⟩ := h V hV hp
    exact ⟨i x, hx, mem_image_of_mem i hr⟩

theorem mem_locus_iff (i : X → F) (r : X → ℕ) (p : F) :
    p ∈ locus i r ↔ ∀ V : Set F, IsOpen V → p ∈ V →
      ∀ k, ∃ x, i x ∈ V ∧ k < r x := by
  simp only [locus, mem_iInter, mem_closedTail_iff]
  exact ⟨fun h V hV hp k => h k V hV hp, fun h k V hV hp => h V hV hp k⟩

theorem open_subset_compl_closedTail_iff (i : X → F) (r : X → ℕ) (k : ℕ)
    {V : Set F} (hV : IsOpen V) :
    V ⊆ (closedTail i r k)ᶜ ↔ ∀ x, i x ∈ V → r x ≤ k := by
  constructor
  · intro h x hx
    exact le_of_not_gt fun hr => h hx (subset_closure (mem_image_of_mem i hr))
  · intro h p hp hc
    obtain ⟨x, hx, hr⟩ := (mem_closedTail_iff i r k p).mp hc V hV hp
    exact (not_lt_of_ge (h x hx)) hr

theorem isOpen_compl_closedTail (i : X → F) (r : X → ℕ) (k : ℕ) :
    IsOpen (closedTail i r k)ᶜ := (isClosed_closedTail i r k).isOpen_compl

theorem locus_eq_empty_of_bounded (i : X → F) {r : X → ℕ} (h : Bounded r) :
    locus i r = ∅ := by
  obtain ⟨k, hk⟩ := h
  have ht : tail r k = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x hx => not_lt_of_ge (hk x) hx)
  apply eq_empty_of_subset_empty
  exact (iInter_subset (closedTail i r) k).trans (by simp [closedTail, ht])

theorem locus_eq_empty_iff_locally_bounded (i : X → F) (r : X → ℕ) :
    locus i r = ∅ ↔ ∀ p : F, ∃ (V : Set F) (k : ℕ), IsOpen V ∧ p ∈ V ∧
      ∀ x, i x ∈ V → r x ≤ k := by
  classical
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h p
    obtain ⟨k, hk⟩ := not_forall.mp (fun hh => h p (mem_iInter.mpr hh))
    exact ⟨(closedTail i r k)ᶜ, k, isOpen_compl_closedTail i r k, hk,
      (open_subset_compl_closedTail_iff i r k (isOpen_compl_closedTail i r k)).mp
        (Subset.rfl)⟩
  · intro h p hp
    obtain ⟨V, k, ho, hV, hk⟩ := h p
    obtain ⟨x, hx, hr⟩ := (mem_locus_iff i r p).mp hp V ho hV k
    exact (not_lt_of_ge (hk x hx)) hr

theorem unbounded_of_locus_nonempty {i : X → F} {r : X → ℕ}
    (h : (locus i r).Nonempty) (k : ℕ) : ∃ x, k < r x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨x, _, hr⟩ := (mem_locus_iff i r p).mp hp univ isOpen_univ trivial k
  exact ⟨x, hr⟩

/-- Compactness of the first closed tail suffices, including in an ambient
space that is not compact. -/
theorem locus_nonempty_iff_of_isCompact (i : X → F) (r : X → ℕ)
    (hc : IsCompact (closedTail i r 0)) :
    (locus i r).Nonempty ↔ ∀ k, ∃ x, k < r x := by
  constructor
  · exact unbounded_of_locus_nonempty
  · intro h
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun k => closedTail_antitone i r (Nat.le_succ k))
      (fun k => let ⟨x, hx⟩ := h k; ⟨i x, subset_closure (mem_image_of_mem i hx)⟩)
      hc (isClosed_closedTail i r)

theorem locus_nonempty_iff_of_compact_range_closure (i : X → F) (r : X → ℕ)
    (hc : IsCompact (closure (range i))) :
    (locus i r).Nonempty ↔ ∀ k, ∃ x, k < r x :=
  locus_nonempty_iff_of_isCompact i r
    (hc.of_isClosed_subset isClosed_closure (closure_mono (image_subset_range _ _)))

theorem locus_nonempty_iff [CompactSpace F] (i : X → F) (r : X → ℕ) :
    (locus i r).Nonempty ↔ ∀ k, ∃ x, k < r x :=
  locus_nonempty_iff_of_isCompact i r (isClosed_closedTail i r 0).isCompact

theorem locus_eq_empty_iff_bounded [CompactSpace F] (i : X → F) (r : X → ℕ) :
    locus i r = ∅ ↔ Bounded r := by
  rw [← not_nonempty_iff_eq_empty, locus_nonempty_iff]
  simp [Bounded, not_forall, not_exists]

theorem locally_bounded_iff_bounded [CompactSpace F] (i : X → F) (r : X → ℕ) :
    (∀ p : F, ∃ (V : Set F) (k : ℕ), IsOpen V ∧ p ∈ V ∧
      ∀ x, i x ∈ V → r x ≤ k) ↔ Bounded r :=
  (locus_eq_empty_iff_locally_bounded i r).symm.trans (locus_eq_empty_iff_bounded i r)

/-- High source rank eventually forces high target rank. This condition
reflects boundedness of the target rank along the supplied map. -/
def Controls (r : X → ℕ) (s : Y → ℕ) (f : X → Y) : Prop :=
  ∀ k, ∃ l, ∀ x, l < r x → k < s (f x)

theorem Controls.id (r : X → ℕ) : Controls r r id := fun k => ⟨k, fun _ h => h⟩

theorem Controls.comp {Z : Type*} {r : X → ℕ} {s : Y → ℕ} {t : Z → ℕ}
    {f : X → Y} {g : Y → Z} (hf : Controls r s f) (hg : Controls s t g) :
    Controls r t (g ∘ f) := by
  intro k
  obtain ⟨j, hj⟩ := hg k
  obtain ⟨l, hl⟩ := hf j
  exact ⟨l, fun x hx => hj (f x) (hl x hx)⟩

theorem Controls.bounded_reflect {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : Controls r s f) (hs : Bounded (s ∘ f)) : Bounded r := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := h k
  exact ⟨l, fun x => le_of_not_gt fun hx => not_lt_of_ge (hk x) (hl x hx)⟩

theorem image_closedTail_subset {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ}
    {f : X → Y} {g : F → G} (hg : Continuous g) (comm : ∀ x, j (f x) = g (i x))
    {k l : ℕ} (hr : ∀ x, l < r x → k < s (f x)) :
    g '' closedTail i r l ⊆ closedTail j s k := by
  rintro _ ⟨p, hp, rfl⟩
  apply (mem_closedTail_iff j s k (g p)).mpr
  intro V hV hpV
  obtain ⟨x, hx, hxl⟩ :=
    (mem_closedTail_iff i r l p).mp hp (g ⁻¹' V) (hV.preimage hg) hpV
  exact ⟨f x, by rw [comm]; exact hx, hr x hxl⟩

theorem image_locus_subset {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ}
    {f : X → Y} {g : F → G} (hg : Continuous g) (comm : ∀ x, j (f x) = g (i x))
    (hr : Controls r s f) : g '' locus i r ⊆ locus j s := by
  rintro _ ⟨p, hp, rfl⟩
  apply mem_iInter.mpr
  intro k
  obtain ⟨l, hl⟩ := hr k
  exact image_closedTail_subset hg comm hl (mem_image_of_mem g (mem_iInter.mp hp l))

/-- Compact source tails allow lifting a limit from the target using compact
fibres. The coverage premise is only required cofinally on the tails. -/
theorem locus_subset_image_of_tail_coverage [T2Space G]
    {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ} {g : F → G}
    (hg : Continuous g) (hc : IsCompact (closedTail i r 0))
    (coverage : ∀ l, ∃ k, j '' tail s k ⊆ g '' (i '' tail r l)) :
    locus j s ⊆ g '' locus i r := by
  intro p hp
  let fibre := fun l => closedTail i r l ∩ g ⁻¹' {p}
  have hclosed (l) : IsClosed (fibre l) := isClosed_closure.inter (isClosed_singleton.preimage hg)
  have hnonempty (l) : (fibre l).Nonempty := by
    obtain ⟨k, hk⟩ := coverage l
    have himage : IsClosed (g '' closedTail i r l) :=
      ((hc.of_isClosed_subset (isClosed_closedTail i r l)
        (closedTail_antitone i r (Nat.zero_le l))).image hg).isClosed
    have hm : p ∈ g '' closedTail i r l :=
      closure_minimal (hk.trans (image_mono subset_closure)) himage
        (mem_iInter.mp hp k)
    obtain ⟨x, hx, he⟩ := hm
    exact ⟨x, hx, he⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed fibre
    (fun l _ h => ⟨closedTail_antitone i r (Nat.le_succ l) h.1, h.2⟩)
    hnonempty (hc.of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  exact ⟨x, mem_iInter.mpr (fun l => (mem_iInter.mp hx l).1), (mem_iInter.mp hx 0).2⟩

theorem image_locus_eq [CompactSpace F] [T2Space G]
    {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ}
    {f : X → Y} {g : F → G} (hg : Continuous g) (comm : ∀ x, j (f x) = g (i x))
    (hf : Function.Surjective f) (forward : Controls r s f) (reverse : Controls (s ∘ f) r id) :
    g '' locus i r = locus j s := by
  apply Subset.antisymm (image_locus_subset hg comm forward)
  apply locus_subset_image_of_tail_coverage hg (isClosed_closedTail i r 0).isCompact
  intro l
  obtain ⟨k, hk⟩ := reverse l
  refine ⟨k, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨i x, mem_image_of_mem i (hk x hy), (comm x).symm⟩

/-- The complement of a budget sublevel is its tail. Exhaustion is needed
only to represent such a filtration by a natural-valued least budget. -/
def filtrationLocus (i : X → F) (budget : ℕ → Set X) : Set F :=
  ⋂ k, closure (i '' (budget k)ᶜ)

theorem filtrationLocus_eq_locus (i : X → F) {budget : ℕ → Set X}
    (hm : Monotone budget) (hex : ∀ x, ∃ k, x ∈ budget k) :
    filtrationLocus i budget = locus i (fun x => @Nat.find _ (Classical.decPred _) (hex x)) := by
  classical
  unfold filtrationLocus locus closedTail
  congr 1
  funext k
  congr 2
  ext x
  change ¬ x ∈ budget k ↔ k < Nat.find (hex x)
  rw [← not_le]
  exact not_congr ⟨fun hx => Nat.find_min' (hex x) hx,
    fun h => hm h (Nat.find_spec (hex x))⟩

theorem image_nonattaining_subset_filtrationLocus (i : X → F) (budget : ℕ → Set X) :
    i '' {x | ∀ k, x ∉ budget k} ⊆ filtrationLocus i budget := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iInter.mpr fun k => subset_closure (mem_image_of_mem i (hx k))

theorem filtrationLocus_eq_empty_iff_uniform_budget [CompactSpace F]
    (i : X → F) {budget : ℕ → Set X} (hm : Monotone budget) :
    filtrationLocus i budget = ∅ ↔ ∃ k, budget k = univ := by
  classical
  constructor
  · intro h
    by_contra! hn
    have ht (k : ℕ) : (budget k)ᶜ.Nonempty :=
      nonempty_compl.mpr (hn k)
    have he : (filtrationLocus i budget).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
        (fun k => closure_mono (image_mono (compl_subset_compl.mpr (hm (Nat.le_succ k)))))
        (fun k => ((ht k).image i).mono subset_closure) isClosed_closure.isCompact
        (fun _ => isClosed_closure)
    exact (not_nonempty_iff_eq_empty.mpr h) he
  · rintro ⟨k, hk⟩
    apply eq_empty_of_subset_empty
    exact (iInter_subset (fun l => closure (i '' (budget l)ᶜ)) k).trans (by simp [hk])

end CRT.Escape
