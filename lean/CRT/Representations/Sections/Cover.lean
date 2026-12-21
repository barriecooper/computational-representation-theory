module

public import CRT.Representations.Gluing.Budget

/-!
# Gluing actual sections over input domains

The sets here consist of inputs. Use `coverEquiv` to recover internal
states from compatible sections on the patches. The later pushout results
combine this comparison with a separate interface between diagrams.
-/

@[expose] public section

namespace Incidence.BoundarySpan

open Set

variable {X Y ι : Type*} (B : BoundarySpan X Y)

/-- Choose a full state for each input in the set. -/
abbrev On (D : Set X) := B.Section (Subtype.val : D → X)

/-- Keep the same state on a smaller patch. -/
def restrictOn {U V : Set X} (h : V ⊆ U) (s : B.On U) : B.On V :=
  ⟨fun x => s.val ⟨x.val, h x.property⟩,
    funext fun x => congrFun s.property ⟨x.val, h x.property⟩⟩

/-- Restricting to the whole patch leaves the section unchanged. -/
@[simp] theorem restrictOn_id {U : Set X} (s : B.On U) :
    B.restrictOn Subset.rfl s = s := rfl

/-- Nested domain restrictions compose without a new choice of states. -/
theorem restrictOn_comp {U V W : Set X} (h : W ⊆ V) (g : V ⊆ U) (s : B.On U) :
    B.restrictOn (h.trans g) s = B.restrictOn h (B.restrictOn g s) := rfl

/-- Patch sections must select identical states on all shared inputs. -/
def CoverFamily (D : ι → Set X) :=
  {s : ∀ i, B.On (D i) // ∀ i j (x : X) (hi : x ∈ D i) (hj : x ∈ D j),
    (s i).val ⟨x, hi⟩ = (s j).val ⟨x, hj⟩}

/-- Choose a containing patch at each input of the union and read its state. -/
noncomputable def assemble (D : ι → Set X) (s : B.CoverFamily D) : B.On (⋃ i, D i) := by
  let index (x : ⋃ i, D i) : ι := Classical.choose (mem_iUnion.mp x.property)
  have hi (x : ⋃ i, D i) : x.val ∈ D (index x) := Classical.choose_spec (mem_iUnion.mp x.property)
  exact ⟨fun x => (s.val (index x)).val ⟨x.val, hi x⟩,
    funext fun x => congrFun (s.val (index x)).property ⟨x.val, hi x⟩⟩

/-- Every patch recovers its original states by overlap agreement. -/
theorem restrictOn_assemble (D : ι → Set X) (s : B.CoverFamily D) (i : ι) :
    B.restrictOn (subset_iUnion D i) (B.assemble D s) = s.val i := by
  apply Subtype.ext
  funext x
  unfold restrictOn assemble
  dsimp only
  exact s.property _ i x.val _ x.property

/-- Equality on a cover is equality of the full sections. -/
theorem on_ext_cover (D : ι → Set X) (s t : B.On (⋃ i, D i))
    (h : ∀ i, B.restrictOn (subset_iUnion D i) s = B.restrictOn (subset_iUnion D i) t) : s = t := by
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact congrFun (congrArg Subtype.val (h i)) ⟨x.val, hi⟩

/-- Matching choices on the input cover encode exactly a section on its union. -/
noncomputable def coverEquiv (D : ι → Set X) : B.On (⋃ i, D i) ≃ B.CoverFamily D where
  toFun s := ⟨fun i => B.restrictOn (subset_iUnion D i) s, fun _ _ _ _ _ => rfl⟩
  invFun := B.assemble D
  left_inv _s := B.on_ext_cover D _ _ (B.restrictOn_assemble D _)
  right_inv s := Subtype.ext (funext (B.restrictOn_assemble D s))

/-- A common prescribed readout survives assembly of the selected states. -/
theorem assemble_observe (D : ι → Set X) (s : B.CoverFamily D) (F : X → Y)
    (h : ∀ i (x : D i), (s.val i).observe x = F x.val) (x : ⋃ i, D i) :
    (B.assemble D s).observe x = F x.val := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
  exact (congrFun (congrArg Section.observe (B.restrictOn_assemble D s i)) ⟨x.val, hi⟩).trans
    (h i ⟨x.val, hi⟩)

/-- Restrict each section along a specified patch refinement. -/
def refineFamily {κ : Type*} {D : ι → Set X} {E : κ → Set X}
    (r : κ → ι) (h : ∀ k, E k ⊆ D (r k)) (s : B.CoverFamily D) : B.CoverFamily E :=
  ⟨fun k => B.restrictOn (h k) (s.val (r k)),
    fun k l x hk hl => s.property (r k) (r l) x (h k hk) (h l hl)⟩

/-- Reading through parent patches preserves the assembled states under refinement. -/
theorem assemble_refine {κ : Type*} {D : ι → Set X} {E : κ → Set X}
    (r : κ → ι) (h : ∀ k, E k ⊆ D (r k)) (s : B.CoverFamily D) :
    B.restrictOn (iUnion_subset fun k => (h k).trans (subset_iUnion D (r k))) (B.assemble D s) =
      B.assemble E (B.refineFamily r h s) := by
  apply B.on_ext_cover E
  intro k
  rw [B.restrictOn_assemble E]
  apply Subtype.ext
  funext x
  exact congrFun (congrArg Subtype.val (B.restrictOn_assemble D s (r k)))
    ⟨x.val, h k x.property⟩

/-- No choices are needed over the empty union. -/
theorem empty_cover_unique (D : Empty → Set X) : Nonempty (Unique (B.On (⋃ i, D i))) := by
  let s : B.CoverFamily D := ⟨fun i => i.elim, fun i => i.elim⟩
  exact ⟨{ default := B.assemble D s, uniq := fun u => B.on_ext_cover D u _ (fun i => i.elim) }⟩

end Incidence.BoundarySpan

namespace Incidence.Pushout

open Set BoundarySpan

variable {S : Signature} {H A B : Presentation S}
  {f : Hom H.toDiagram A.toDiagram} {g : Hom H.toDiagram B.toDiagram}
  {M : Model S} {I O P ι : Type*}

/-- At a fixed composed template the charged global witness is equivalent
to selected compatible sections with the prescribed readout on all patches.
Every patch reuses the same stored template. -/
theorem composed_within_iff_cover (w : Weights S)
    (i : Assignment A M → I) (o : Assignment A M → O) (p : Assignment B M → P)
    (D : ι → Set I) (F : I → O × P) (n : ℕ) :
    (composedClass (f := f) (g := g) w i o p).Within (⋃ k, D k) F n ↔
      storedCost w (presentation f g) ≤ n ∧
      ∃ a : (gluedSpan (f := f) (g := g) i o p).CoverFamily D,
        ∀ k (x : D k), (a.val k).observe x = F x.val := by
  let Y := gluedSpan (f := f) (g := g) i o p
  constructor
  · rintro ⟨_, ⟨s, hs⟩, hb⟩
    exact ⟨hb, Y.coverEquiv D s, fun k x => hs ⟨x.val, mem_iUnion.mpr ⟨k, x.property⟩⟩⟩
  · rintro ⟨hb, a, ha⟩
    exact ⟨(), ⟨Y.assemble D a, Y.assemble_observe D a F ha⟩, hb⟩

/-- When compatible sections exist, the intrinsic cost in the fixed
composed class is exactly its single stored template charge. -/
theorem composed_intrinsic_of_cover (w : Weights S)
    (i : Assignment A M → I) (o : Assignment A M → O) (p : Assignment B M → P)
    (D : ι → Set I) (F : I → O × P)
    (a : (gluedSpan (f := f) (g := g) i o p).CoverFamily D)
    (h : ∀ k (x : D k), (a.val k).observe x = F x.val) :
    (composedClass (f := f) (g := g) w i o p).intrinsic (⋃ k, D k) F =
      (storedCost w (presentation f g) : ENat) := by
  apply le_antisymm
  · apply (WitnessClass.intrinsic_le_iff _).mpr
    exact (composed_within_iff_cover w i o p D F _).mpr ⟨le_rfl, a, h⟩
  · apply le_iInf
    intro _
    exact le_rfl

/-- Infinite intrinsic cost detects the absence of compatible sections for this template. -/
theorem composed_intrinsic_eq_top_iff (w : Weights S)
    (i : Assignment A M → I) (o : Assignment A M → O) (p : Assignment B M → P)
    (D : ι → Set I) (F : I → O × P) :
    (composedClass (f := f) (g := g) w i o p).intrinsic (⋃ k, D k) F = ⊤ ↔
      ¬ ∃ a : (gluedSpan (f := f) (g := g) i o p).CoverFamily D,
        ∀ k (x : D k), (a.val k).observe x = F x.val := by
  rw [WitnessClass.intrinsic_eq_top_iff]
  apply not_congr
  constructor
  · rintro ⟨_, h⟩
    exact ((composed_within_iff_cover w i o p D F _).mp ⟨(), h, le_rfl⟩).2
  · intro h
    obtain ⟨t, ht, _⟩ := (composed_within_iff_cover w i o p D F _).mpr ⟨le_rfl, h⟩
    exact ⟨t, ht⟩

/-- Assemble the two spatial families first. The existing charged pushout
then combines their different presentations across the internal interface. -/
theorem composed_cover_budget (w : Weights S)
    (i : Assignment A M → I) (j : Assignment B M → I)
    (o : Assignment A M → O) (p : Assignment B M → P)
    (input_eq : ∀ q : Compatible f g M, i q.val.1 = j q.val.2)
    (D : ι → Set I) (F : I → O × P)
    (a : (BoundarySpan.mk _ i o).CoverFamily D)
    (b : (BoundarySpan.mk _ j p).CoverFamily D)
    (interface : ∀ k (x : D k), ((a.val k).val x).restrict f = ((b.val k).val x).restrict g)
    (observed : ∀ k (x : D k), ((a.val k).observe x, (b.val k).observe x) = F x.val) :
    let C := composedClass (f := f) (g := g) w i o p
    C.Within (⋃ k, D k) F (storedCost w A + storedCost w B) ∧
    ((∀ a, Function.Injective (g.vertex a)) → (∀ r, Function.Injective (g.occurrence r)) →
      C.Within (⋃ k, D k) F (storedCost w A + storedCost w B - storedCost w H)) := by
  let u := (BoundarySpan.mk _ i o).assemble D a
  let v := (BoundarySpan.mk _ j p).assemble D b
  apply composed_budget w i j o p input_eq u v
  · intro x
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    have ha : u.val x = (a.val k).val ⟨x.val, hk⟩ :=
      congrFun (congrArg Subtype.val (restrictOn_assemble _ D a k)) ⟨x.val, hk⟩
    have hb : v.val x = (b.val k).val ⟨x.val, hk⟩ :=
      congrFun (congrArg Subtype.val (restrictOn_assemble _ D b k)) ⟨x.val, hk⟩
    rw [ha, hb]
    exact interface k ⟨x.val, hk⟩
  · intro x
    obtain ⟨k, hk⟩ := mem_iUnion.mp x.property
    exact (Prod.ext
      (congrFun (congrArg Section.observe (restrictOn_assemble _ D a k)) ⟨x.val, hk⟩)
      (congrFun (congrArg Section.observe (restrictOn_assemble _ D b k)) ⟨x.val, hk⟩)).trans
      (observed k ⟨x.val, hk⟩)

end Incidence.Pushout
