module

public import CRT.Representations.Sections.Atlas
public import CRT.Algebraic.Deformation.Lifting.HigherDescent
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace Incidence.OverlapSections

open Set Linearized

variable {I S R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
variable (P : I → Set S)

abbrev Patches (V : Type*) := ∀ i, P i → V
abbrev Edges (V : Type*) := ∀ i j, (P i ∩ P j : Set S) → V
abbrev Triples (V : Type*) := ∀ i j k, (P i ∩ P j ∩ P k : Set S) → V

/-- Actual restriction to the indicated subdomain. -/
def restrict {U U' : Set S} (h : U' ⊆ U) : (U → V) →ₗ[R] (U' → V) where
  toFun f x := f ⟨x.val, h x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_comp {U U' U'' : Set S} (h : U'' ⊆ U') (g : U' ⊆ U) :
    (restrict (R := R) (V := V) h).comp (restrict g) = restrict (h.trans g) := rfl

def difference : Patches P V →ₗ[R] Edges P V where
  toFun f i j x := f i ⟨x.val, x.property.1⟩ - f j ⟨x.val, x.property.2⟩
  map_add' f g := by
    funext i j x
    simp only [Pi.add_apply]
    abel
  map_smul' a f := by
    funext i j x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

def triple : Edges P V →ₗ[R] Triples P V where
  toFun e i j k x :=
    e i j ⟨x.val, x.property.1⟩ + e j k ⟨x.val, x.property.1.2, x.property.2⟩ -
      e i k ⟨x.val, x.property.1.1, x.property.2⟩
  map_add' f g := by
    funext i j k x
    simp only [Pi.add_apply]
    abel
  map_smul' a f := by
    funext i j k x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_add]

theorem triple_difference :
    (triple (R := R) (V := V) P).comp (difference P) = 0 := by
  apply LinearMap.ext
  intro f
  funext i j k x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, difference, triple, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.zero_apply]
  abel

def complex : OverlapComplex R (Patches P V) (Edges P V) (Triples P V) :=
  ⟨difference P, triple P, triple_difference P⟩

def pointwise {J : Type*} {D : J → Type*} (L : V →ₗ[R] W) :
    (∀ j, D j → V) →ₗ[R] (∀ j, D j → W) where
  toFun f j x := L (f j x)
  map_add' f g := by funext j x; exact L.map_add _ _
  map_smul' a f := by funext j x; exact L.map_smul _ _

def pointwiseEdges (L : V →ₗ[R] W) : Edges P V →ₗ[R] Edges P W where
  toFun e i j x := L (e i j x)
  map_add' f g := by funext i j x; exact L.map_add _ _
  map_smul' a f := by funext i j x; exact L.map_smul _ _

def descent (L : V →ₗ[R] W) :
    HigherDescent R (Patches P V) (Edges P V) (Triples P V) (Patches P W) (Edges P W) where
  state := complex P
  patchTarget := pointwise L
  edgeTarget := pointwiseEdges P L
  targetDifference := difference P
  commutes := by
    apply LinearMap.ext
    intro f
    funext i j x
    exact L.map_sub _ _

/-- Encode actual section states by retaining their input coordinate. -/
def span (L : V →ₗ[R] W) : BoundarySpan S W := ⟨S × V, Prod.fst, L ∘ Prod.snd⟩

def sectionFamily (L : V →ₗ[R] W) (f : Patches P V) :
    ∀ i, (span (S := S) L).On (P i) :=
  fun i => ⟨fun x => (x.val, f i x), rfl⟩

theorem matching_iff (L : V →ₗ[R] W) (f : Patches P V) :
    difference (R := R) P f = 0 ↔
      ∃ fam : (span (S := S) L).CoverFamily P, fam.val = sectionFamily P L f := by
  constructor
  · intro h
    refine ⟨⟨sectionFamily P L f, fun i j x hi hj => Prod.ext rfl ?_⟩, rfl⟩
    have hd := congrFun (congrFun (congrFun h i) j) ⟨x, hi, hj⟩
    exact sub_eq_zero.mp hd
  · rintro ⟨fam, hf⟩
    funext i j x
    have he := fam.property i j x.val x.property.1 x.property.2
    rw [hf] at he
    exact sub_eq_zero.mpr (congrArg (fun s : S × V => s.2) he)

def observable (L : V →ₗ[R] W) (f : (descent P L).LocalLifts) :
    (span (S := S) L).ObservableFamily P :=
  ⟨sectionFamily P L f.val, fun i j x hi hj => by
    have h := LinearMap.mem_ker.mp f.property
    have h' := congrFun (congrFun (congrFun h i) j) ⟨x,hi,hj⟩
    exact sub_eq_zero.mp h'⟩

theorem corrected_sections (L : V →ₗ[R] W) (x : (descent P L).LocalLifts)
    (h : (descent P L).connecting ((descent P L).localTargets.rangeRestrict x) = 0) :
    ∃ y : (descent P L).LocalLifts, (descent P L).localTargets y = (descent P L).localTargets x ∧
      ∃ s : (span (S := S) L).On (⋃ i, P i), ∀ i,
        (span (S := S) L).restrictOn (subset_iUnion P i) s = sectionFamily P L y.val i := by
  obtain ⟨y, hy, hmatch⟩ := ((descent P L).connecting_zero_iff x).mp h
  have hz : difference (R := R) P y.val = 0 := congrArg Subtype.val hmatch
  obtain ⟨fam, hf⟩ := (matching_iff P L y.val).mp hz
  refine ⟨y, hy, (span (S := S) L).assemble P fam, fun i => ?_⟩
  rw [(span (S := S) L).restrictOn_assemble P fam i, hf]

end Incidence.OverlapSections
