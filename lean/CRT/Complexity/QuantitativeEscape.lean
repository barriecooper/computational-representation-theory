module

public import CRT.Complexity.Escape
public import CRT.Representations.Sections.IntrinsicCost
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace CRT.Escape

open Set
open scoped ENat

variable {X Y F G : Type*} [TopologicalSpace F] [TopologicalSpace G]

theorem controls_iff_sublevels (r : X → ℕ) (s : Y → ℕ) (f : X → Y) :
    Controls r s f ↔ ∀ k, ∃ l, ∀ x, s (f x) ≤ k → r x ≤ l := by
  constructor <;> intro h k
  · obtain ⟨l, hl⟩ := h k
    exact ⟨l, fun x hx => le_of_not_gt (fun hr => (not_lt_of_ge hx) (hl x hr))⟩
  · obtain ⟨l, hl⟩ := h k
    exact ⟨l, fun x hx => lt_of_not_ge (fun hs => (not_lt_of_ge (hl x hs)) hx)⟩

/-- The least source bound on each inverse target sublevel. Its definition
uses classical decidability of a predicate on the whole source. -/
noncomputable def Controls.majorant {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : Controls r s f) (k : ℕ) : ℕ := by
  classical
  exact Nat.find ((controls_iff_sublevels r s f).mp h k)

theorem Controls.majorant_spec {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : Controls r s f) (k l : ℕ) :
    h.majorant k ≤ l ↔ ∀ x, s (f x) ≤ k → r x ≤ l := by
  classical
  constructor
  · intro hl x hx
    exact (Nat.find_spec ((controls_iff_sublevels r s f).mp h k) x hx).trans hl
  · exact Nat.find_min' ((controls_iff_sublevels r s f).mp h k)

theorem Controls.majorant_mono {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : Controls r s f) : Monotone h.majorant := by
  intro k l hkl
  exact (h.majorant_spec k _).mpr fun x hx =>
    (h.majorant_spec l _).mp le_rfl x (hx.trans hkl)

theorem Controls.le_majorant {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : Controls r s f) (x : X) : r x ≤ h.majorant (s (f x)) :=
  (h.majorant_spec _ _).mp le_rfl x le_rfl

theorem controls_iff_monotone_majorant (r : X → ℕ) (s : Y → ℕ) (f : X → Y) :
    Controls r s f ↔ ∃ h : ℕ → ℕ, Monotone h ∧ ∀ x, r x ≤ h (s (f x)) := by
  constructor
  · intro h
    exact ⟨h.majorant, h.majorant_mono, h.le_majorant⟩
  · rintro ⟨h, hm, hh⟩
    exact (controls_iff_sublevels r s f).mpr fun k =>
      ⟨h k, fun x hx => (hh x).trans (hm hx)⟩

theorem Controls.majorant_comp_le {Z : Type*} {r : X → ℕ} {s : Y → ℕ} {t : Z → ℕ}
    {f : X → Y} {g : Y → Z} (hf : Controls r s f) (hg : Controls s t g) (k : ℕ) :
    (hf.comp hg).majorant k ≤ hf.majorant (hg.majorant k) := by
  apply ((hf.comp hg).majorant_spec k _).mpr
  intro x hx
  exact (hf.majorant_spec _ _).mp le_rfl x ((hg.majorant_spec _ _).mp le_rfl (f x) hx)

/-- Explicit thresholds in both directions along a fixed-cost map. -/
theorem controls_of_exact_add {X Y : Type*} {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (c : ℕ) (h : ∀ x, s (f x) = r x + c) :
    Controls r s f ∧ Controls (s ∘ f) r id := by
  constructor
  · intro k
    refine ⟨k, fun x hx => ?_⟩
    rw [h]
    omega
  · intro k
    refine ⟨k + c, fun x hx => ?_⟩
    change k + c < s (f x) at hx
    rw [h] at hx
    exact Nat.lt_of_add_lt_add_right hx

/-- If the source realizes every rank, the additive thresholds are sharp.
Below the offset the inverse target sublevel is empty and its least bound is zero. -/
theorem majorants_of_exact_add {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (c : ℕ) (h : ∀ x, s (f x) = r x + c) (hr : Function.Surjective r) (k : ℕ) :
    (controls_of_exact_add c h).1.majorant k = k - c ∧
      (controls_of_exact_add c h).2.majorant k = k + c := by
  let forward := (controls_of_exact_add c h).1
  let reverse := (controls_of_exact_add c h).2
  constructor
  · apply le_antisymm
    · apply (forward.majorant_spec k _).mpr
      intro x hx
      rw [h] at hx
      omega
    · by_cases hk : c ≤ k
      · obtain ⟨x, hx⟩ := hr (k - c)
        have hs : s (f x) ≤ k := by rw [h, hx]; omega
        exact hx ▸ (forward.majorant_spec k _).mp le_rfl x hs
      · have hz : k - c = 0 := by omega
        rw [hz]
        exact Nat.zero_le _
  · apply le_antisymm
    · apply (reverse.majorant_spec k _).mpr
      intro x hx
      change r x ≤ k at hx
      change s (f x) ≤ k + c
      rw [h]
      exact Nat.add_le_add_right hx c
    · obtain ⟨x, hx⟩ := hr k
      have hl := (reverse.majorant_spec k _).mp le_rfl x (show r x ≤ k from hx.le)
      change s (f x) ≤ _ at hl
      rw [h, hx] at hl
      exact hl

/-- A polynomial majorant includes a constant factor and a shift of the
input by one, so the value at zero does not impose a positivity convention. -/
def PolynomialControl (r : X → ℕ) (s : Y → ℕ) (f : X → Y) : Prop :=
  ∃ C d : ℕ, ∀ x, r x ≤ C * (s (f x) + 1) ^ d

theorem PolynomialControl.controls {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (h : PolynomialControl r s f) : Controls r s f := by
  obtain ⟨C, d, h⟩ := h
  apply (controls_iff_sublevels r s f).mpr
  intro k
  exact ⟨C * (k + 1) ^ d, fun x hx => (h x).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) d))⟩

theorem PolynomialControl.id (r : X → ℕ) : PolynomialControl r r id :=
  ⟨1, 1, fun x => by simp⟩

theorem PolynomialControl.of_affine {r : X → ℕ} {s : Y → ℕ} {f : X → Y}
    (a b : ℕ) (h : ∀ x, r x ≤ a * s (f x) + b) : PolynomialControl r s f := by
  refine ⟨a + b, 1, fun x => (h x).trans ?_⟩
  simp only [pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

theorem PolynomialControl.comp {Z : Type*} {r : X → ℕ} {s : Y → ℕ} {t : Z → ℕ}
    {f : X → Y} {g : Y → Z} (hf : PolynomialControl r s f) (hg : PolynomialControl s t g) :
    PolynomialControl r t (g ∘ f) := by
  obtain ⟨C, d, hf⟩ := hf
  obtain ⟨D, e, hg⟩ := hg
  refine ⟨C * (D + 1) ^ d, e * d, fun x => ?_⟩
  let b := t (g (f x)) + 1
  have hb : 1 ≤ b ^ e := Nat.one_le_pow' e _
  have hstep : s (f x) + 1 ≤ (D + 1) * b ^ e := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (hg (f x)) hb
  calc
    r x ≤ C * (s (f x) + 1) ^ d := hf x
    _ ≤ C * ((D + 1) * b ^ e) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hstep d)
    _ = _ := by simp only [mul_pow, ← pow_mul, mul_assoc, b, Function.comp_apply]

/-- A fixed additive change translates every threshold above the offset
exactly, in the same observation space. -/
theorem closedTail_rank_add (i : X → F) (r : X → ℕ) (k c : ℕ) :
    closedTail i (fun x => r x + c) (k + c) = closedTail i r k := by
  have h : tail (fun x => r x + c) (k + c) = tail r k := by
    ext x
    exact Nat.add_lt_add_iff_right
  unfold closedTail
  rw [h]

/-- Direct comparison of budget filtrations. Source and target may have
objects outside every budget. -/
theorem image_filtrationLocus_subset {i : X → F} {j : Y → G}
    {a : ℕ → Set X} {b : ℕ → Set Y} {f : X → Y} {g : F → G}
    (hg : Continuous g) (comm : ∀ x, j (f x) = g (i x))
    (h : ∀ k, ∃ l, f ⁻¹' b k ⊆ a l) :
    g '' filtrationLocus i a ⊆ filtrationLocus j b := by
  rintro _ ⟨p, hp, rfl⟩
  apply mem_iInter.mpr
  intro k
  obtain ⟨l, hl⟩ := h k
  have hpl : p ∈ closure (i '' (a l)ᶜ) := mem_iInter.mp hp l
  apply mem_closure_iff.mpr
  intro V ho hV
  obtain ⟨_, hx, x, ha, rfl⟩ := mem_closure_iff.mp hpl (g ⁻¹' V) (ho.preimage hg) hV
  exact ⟨j (f x), by rw [comm]; exact hx, mem_image_of_mem j (fun hb => ha (hl hb))⟩

/-- Passing to any cofinal subsequence of a monotone budget filtration
preserves its escape locus. No exhaustion or compactness is needed. -/
theorem filtrationLocus_reindex (i : X → F) {a : ℕ → Set X} (ha : Monotone a)
    {u : ℕ → ℕ} (hu : ∀ k, ∃ l, k ≤ u l) :
    filtrationLocus i (a ∘ u) = filtrationLocus i a := by
  ext p
  simp only [filtrationLocus, mem_iInter, Function.comp_apply]
  constructor
  · intro h k
    obtain ⟨l, hl⟩ := hu k
    exact closure_mono (image_mono (compl_subset_compl.mpr (ha hl))) (h l)
  · exact fun h l => h (u l)

/-- The templates for a rank bound are the actual numerical budgets. A
template realizes a region when it bounds every object observed there. -/
def rankBounds (i : X → F) (r : X → ℕ) : Incidence.WitnessClass F Unit where
  Template := ℕ
  cost := id
  realizes k U _ := ∀ x, i x ∈ U → r x ≤ k
  restrict h hbound x hx := hbound x (h hx)
  congr _ h := h

omit [TopologicalSpace F] in
theorem rankBounds_within_iff (i : X → F) (r : X → ℕ) (V : Set F) (k : ℕ) :
    (rankBounds i r).Within V (fun _ => ()) k ↔ ∀ x, i x ∈ V → r x ≤ k := by
  constructor
  · rintro ⟨l, h, hl⟩ x hx
    exact (h x hx).trans hl
  · exact fun h => ⟨k, h, le_rfl⟩

/-- Least uniform rank bound over open neighbourhoods within the stated region,
and infinity when no finite bound is available. -/
noncomputable def localRankWithin (i : X → F) (r : X → ℕ) (U : Set F) (p : F) : ℕ∞ :=
  (rankBounds i r).pointCost U (fun _ => ()) p

noncomputable def localRank (i : X → F) (r : X → ℕ) (p : F) : ℕ∞ :=
  localRankWithin i r univ p

theorem localRankWithin_mono_region (i : X → F) (r : X → ℕ) {U V : Set F}
    (h : U ⊆ V) (p : F) : localRankWithin i r V p ≤ localRankWithin i r U p := by
  apply le_iInf
  intro W
  exact iInf_le (fun N : Incidence.WitnessClass.Neighbourhood V p =>
    (rankBounds i r).intrinsic N.val (fun _ => ()))
    ⟨W.val, W.property.1, W.property.2.1, W.property.2.2.trans h⟩

theorem localRank_le_iff (i : X → F) (r : X → ℕ) (p : F) (k : ℕ) :
    localRank i r p ≤ (k : ℕ∞) ↔ p ∉ closedTail i r k := by
  change (rankBounds i r).pointCost univ (fun _ => ()) p ≤ _ ↔ _
  rw [(rankBounds i r).pointCost_le_iff]
  constructor
  · rintro ⟨V, hV⟩
    exact (open_subset_compl_closedTail_iff i r k V.property.1).mpr
      ((rankBounds_within_iff i r V.val k).mp hV) V.property.2.1
  · intro hp
    let V := (closedTail i r k)ᶜ
    have ho : IsOpen V := isOpen_compl_closedTail i r k
    exact ⟨⟨V, ho, hp, subset_univ _⟩, (rankBounds_within_iff i r V k).mpr
      ((open_subset_compl_closedTail_iff i r k ho).mp Subset.rfl)⟩

theorem localRank_eq_top_iff (i : X → F) (r : X → ℕ) (p : F) :
    localRank i r p = ⊤ ↔ p ∈ locus i r := by
  constructor
  · intro h
    exact mem_iInter.mpr fun k => by
      by_contra hk
      have hle := (localRank_le_iff i r p k).mpr hk
      simp [h] at hle
  · intro h
    by_contra hn
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hn
    exact (localRank_le_iff i r p k).mp hk.ge (mem_iInter.mp h k)

theorem isOpen_localRank_le (i : X → F) (r : X → ℕ) (k : ℕ) :
    IsOpen {p | localRank i r p ≤ (k : ℕ∞)} := by
  convert isOpen_compl_closedTail i r k using 1
  ext p
  exact localRank_le_iff i r p k

theorem rank_le_localRank_at_image (i : X → F) (r : X → ℕ) (x : X) :
    (r x : ℕ∞) ≤ localRank i r (i x) := by
  by_cases h : localRank i r (i x) = ⊤
  · simp [h]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    have hc := (localRank_le_iff i r (i x) k).mp hk.ge
    have hr : r x ≤ k := le_of_not_gt fun hx => hc (subset_closure (mem_image_of_mem i hx))
    rw [← hk]
    exact ENat.natCast_le_natCast.mpr hr

/-- The supremum of the local ranks equals the global rank supremum even
without compactness. Compactness is needed to pass from pointwise finiteness
to finiteness of this supremum. -/
theorem iSup_localRank_eq (i : X → F) (r : X → ℕ) :
    (⨆ p, localRank i r p) = ⨆ x, (r x : ℕ∞) := by
  apply le_antisymm
  · apply iSup_le
    intro p
    by_cases h : (⨆ x, (r x : ℕ∞)) = ⊤
    · simp [h]
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
      rw [← hk]
      apply (localRank_le_iff i r p k).mpr
      have hr (x : X) : r x ≤ k :=
        ENat.natCast_le_natCast.mp ((le_iSup (fun x => (r x : ℕ∞)) x).trans hk.symm.le)
      have ht : tail r k = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun x hx => not_lt_of_ge (hr x) hx)
      simp [closedTail, ht]
  · exact iSup_le fun x => (rank_le_localRank_at_image i r x).trans (le_iSup _ (i x))

theorem upperSemicontinuous_localRank (i : X → F) (r : X → ℕ) :
    UpperSemicontinuous (localRank i r) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  by_cases ha : a = ⊤
  · subst a
    convert (isClosed_locus i r).isOpen_compl using 1
    ext p
    exact lt_top_iff_ne_top.trans (not_congr (localRank_eq_top_iff i r p))
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ha
    rw [← hk]
    cases k with
    | zero =>
      convert (isOpen_empty : IsOpen (∅ : Set F)) using 1
      ext p
      simp
    | succ k =>
      convert isOpen_localRank_le i r k using 1
      ext p
      change localRank i r p < ((k + 1 : ℕ) : ℕ∞) ↔ localRank i r p ≤ (k : ℕ∞)
      by_cases hp : localRank i r p = ⊤
      · simp [hp]
      · obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hp
        rw [← hl, ENat.natCast_lt_natCast, ENat.natCast_le_natCast]
        exact Nat.lt_succ_iff

/-- A closed embedding preserves all finite thresholds at the compared
points, hence preserves the extended local profile. -/
theorem localRank_closedEmbedding {g : F → G} (hg : Topology.IsClosedEmbedding g)
    (i : X → F) (r : X → ℕ) (p : F) :
    localRank (g ∘ i) r (g p) = localRank i r p := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  change localRank (g ∘ i) r (g p) ≤ (k : ℕ∞) ↔ localRank i r p ≤ (k : ℕ∞)
  rw [localRank_le_iff, localRank_le_iff]
  have h : closedTail (g ∘ i) r k = g '' closedTail i r k := by
    unfold closedTail
    change closure ((fun x => g (i x)) '' tail r k) = _
    rw [← image_image g i, hg.closure_image_eq]
  rw [h]
  exact not_congr hg.injective.mem_set_image

theorem localRank_le_majorant {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ}
    {f : X → Y} {g : F → G} (hg : Continuous g) (comm : ∀ x, j (f x) = g (i x))
    (h : Controls r s f) {p : F} {k : ℕ} (hk : localRank j s (g p) ≤ (k : ℕ∞)) :
    localRank i r p ≤ (h.majorant k : ℕ∞) := by
  apply (localRank_le_iff i r p _).mpr
  intro hp
  apply (localRank_le_iff j s (g p) k).mp hk
  apply image_closedTail_subset hg comm _ (mem_image_of_mem g hp)
  intro x hx
  exact lt_of_not_ge (fun hs => (not_lt_of_ge ((h.majorant_spec k _).mp le_rfl x hs)) hx)

/-- Reverse transport of a finite local bound uses a bound on the whole
observation fibre. A bound at a single preimage point would not suffice. -/
theorem localRank_target_le_of_fibre [T2Space G]
    {i : X → F} {j : Y → G} {r : X → ℕ} {s : Y → ℕ} {g : F → G}
    (hg : Continuous g) {p : G} {k l : ℕ} (hc : IsCompact (closedTail i r l))
    (coverage : j '' tail s k ⊆ g '' (i '' tail r l))
    (hf : ∀ q, g q = p → localRank i r q ≤ (l : ℕ∞)) :
    localRank j s p ≤ (k : ℕ∞) := by
  apply (localRank_le_iff j s p k).mpr
  intro hp
  have himage : IsClosed (g '' closedTail i r l) := (hc.image hg).isClosed
  obtain ⟨q, hq, he⟩ := closure_minimal
    (coverage.trans (image_mono subset_closure)) himage hp
  exact (localRank_le_iff i r q l).mp (hf q he) hq

end CRT.Escape
