module

public import Incidence.DiamondQuotientHomology
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace Incidence.DiamondRepresentation

open Matrix

/-- A diagonal entry is an algebra character on the actual supported image. -/
def imageDiagonal (a : ℂ) (i : Fin 4) : imageAlgebra a →+* ℂ where
  toFun m := m.val i i
  map_zero' := rfl
  map_one' := Matrix.one_apply_eq i
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.val * y.val) i i = x.val i i * y.val i i
    rw [((image_support_iff a x.val).1 x.property).1,
      ((image_support_iff a y.val).1 y.property).1, incidence_entries, incidence_entries]
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> simp

def familyDiagonal (a : ℂ) (i : Fin 4) : familyQuotient a →+* ℂ :=
  (imageDiagonal a i).comp (comparison a).toRingHom

theorem familyDiagonal_coords (a : ℂ) (i : Fin 4) (u : QuotientCoordinates ℂ) :
    familyDiagonal a i (familyLinear a u) = u.1 i := by
  change action (weights a) (representatives u) i i = u.1 i
  fin_cases i <;> rfl

theorem imageDiagonal_vertex (a : ℂ) (i j : Fin 4) :
    familyDiagonal a i (familyVertex a j) = if i = j then 1 else 0 := by
  rw [familyVertex, familyDiagonal_coords]
  simp [vertexCoordinates, Pi.single_apply]

/-- The one-dimensional module at a vertex, with action through its
diagonal character. The character is part of the type, so the different
vertex actions can coexist. -/
def DiagonalSimple (A : Type*) [Ring A] (_ : A →+* ℂ) := ℂ
deriving AddCommGroup

instance {A : Type*} [Ring A] (χ : A →+* ℂ) : Module A (DiagonalSimple A χ) :=
  show Module A ℂ from Module.compHom ℂ χ

theorem diagonalSimple_isSimple {A : Type*} [Ring A] (χ : A →+* ℂ)
    (hχ : Function.Surjective χ) : IsSimpleModule A (DiagonalSimple A χ) := by
  let : RingHomSurjective χ := ⟨hχ⟩
  let f : DiagonalSimple A χ →ₛₗ[χ] ℂ :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (f.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem familySimple_isSimple (a : ℂ) (i : Fin 4) :
    IsSimpleModule (familyQuotient a) (DiagonalSimple _ (familyDiagonal a i)) := by
  apply diagonalSimple_isSimple
  intro z
  refine ⟨familyLinear a (Pi.single i z, 0, 0), ?_⟩
  rw [familyDiagonal_coords]
  change (Pi.single i z : Fin 4 → ℂ) i = z
  simp

theorem imageSimple_isSimple (i : Fin 4) :
    IsSimpleModule (imageAlgebra (0 : ℂ)) (DiagonalSimple _ (imageDiagonal 0 i)) := by
  apply diagonalSimple_isSimple
  intro z
  refine ⟨comparison 0 (familyLinear 0 (Pi.single i z, 0, 0)), ?_⟩
  change familyDiagonal 0 i (familyLinear 0 (Pi.single i z, 0, 0)) = z
  rw [familyDiagonal_coords]
  change (Pi.single i z : Fin 4 → ℂ) i = z
  simp

def columnHead {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A) :
    regularColumn e →ₗ[A] DiagonalSimple A χ where
  toFun x := χ x.val
  map_add' x y := map_add χ x.val y.val
  map_smul' a x := map_mul χ a x.val

theorem columnHead_surjective {A : Type*} [Ring A] (χ : A →+* ℂ) (e : A)
    (he : e * e = e) (hχ : χ e = 1) (h : Function.Surjective χ) :
    Function.Surjective (columnHead χ e) := by
  intro z
  obtain ⟨x, hx⟩ := h z
  refine ⟨regularProjection e he x, ?_⟩
  change χ (x * e) = z
  rw [map_mul, hχ, mul_one, hx]

abbrev familyHead (a : ℂ) (i : Fin 4) :=
  columnHead (familyDiagonal a i) (familyVertex a i)

abbrev imageHead (i : Fin 4) :=
  columnHead (imageDiagonal (0 : ℂ) i) (zeroVertex i)

theorem familyHead_source (a : ℂ) (v : SourceColumn) :
    familyHead a 0 (familySource a v) = (show DiagonalSimple _ (familyDiagonal a 0) from v 0) :=
  familyDiagonal_coords a 0 (sourceColumn v)

theorem imageHead_source (v : SourceColumn) :
    imageHead 0 (imageSource v) = (show DiagonalSimple _ (imageDiagonal 0 0) from v 0) :=
  familyDiagonal_coords 0 0 (sourceColumn v)

theorem familyHead_source_surjective (a : ℂ) : Function.Surjective (familyHead a 0) :=
  fun z => ⟨familySource a ![z, 0, 0, 0], familyHead_source a _⟩

theorem imageHead_source_surjective : Function.Surjective (imageHead 0) :=
  fun z => ⟨imageSource ![z, 0, 0, 0], imageHead_source _⟩

/-- The source augmentation target is unchanged, and its scalar action
factors through the actual image comparison. -/
def compareSimple (i : Fin 4) :
    DiagonalSimple _ (familyDiagonal 0 i) →ₛₗ[(comparison (0 : ℂ)).toRingHom]
      DiagonalSimple _ (imageDiagonal 0 i) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compareSimple_universal {M : Type*} [AddCommGroup M]
    [Module (imageAlgebra (0 : ℂ)) M] (i : Fin 4)
    (f : DiagonalSimple _ (familyDiagonal 0 i) →ₛₗ[(comparison (0 : ℂ)).toRingHom] M) :
    ∃! g : DiagonalSimple _ (imageDiagonal 0 i) →ₗ[imageAlgebra (0 : ℂ)] M,
      ∀ x, g (compareSimple i x) = f x := by
  let g : DiagonalSimple _ (imageDiagonal 0 i) →ₗ[imageAlgebra (0 : ℂ)] M :=
    { toFun := fun x => f x
      map_add' := fun x y => f.map_add x y
      map_smul' := by
        intro b x
        obtain ⟨a, rfl⟩ := comparison_surjective (0 : ℂ) b
        exact f.map_smulₛₗ a x }
  refine ⟨g, fun _ => rfl, ?_⟩
  intro g' hg'
  apply LinearMap.ext
  intro x
  exact hg' x

theorem quotientHead_commutes (x : FamilyColumn 0 0) :
    imageHead 0 (compareImageColumn 0 x) = compareSimple 0 (familyHead 0 0 x) := rfl

theorem familyMiddle_exact (a : ℂ) :
    LinearMap.range (familyMiddleDifferential a) = LinearMap.ker (familyHead a 0) := by
  ext y
  obtain ⟨v, rfl⟩ := familySource_surjective a y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨l, hl⟩ := familyLeft_surjective a x.1
    obtain ⟨r, hr⟩ := familyRight_surjective a x.2
    rw [show x = (familyLeft a l, familyRight a r) from Prod.ext hl.symm hr.symm,
      familyMiddle_coords a (l, r)] at hx
    have h := familySource_injective a hx
    change familyHead a 0 (familySource a v) = 0
    rw [familyHead_source, ← h]
    rfl
  · intro h
    change familyHead a 0 (familySource a v) = 0 at h
    rw [familyHead_source] at h
    have hv : v ∈ LinearMap.ker sourceHead := h
    rw [← sourceDifferential_exact a] at hv
    obtain ⟨w, hw⟩ := hv
    exact ⟨(familyLeft a w.1, familyRight a w.2),
      (familyMiddle_coords a w).trans (congrArg (familySource a) hw)⟩

theorem imageMiddle_exact :
    LinearMap.range imageMiddleDifferential = LinearMap.ker (imageHead 0) := by
  ext y
  obtain ⟨v, rfl⟩ := imageSource_surjective y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨l, hl⟩ := imageLeft_surjective x.1
    obtain ⟨r, hr⟩ := imageRight_surjective x.2
    rw [show x = (imageLeft l, imageRight r) from Prod.ext hl.symm hr.symm,
      imageMiddle_coords (l, r)] at hx
    have h := imageSource_injective hx
    change imageHead 0 (imageSource v) = 0
    rw [imageHead_source, ← h]
    rfl
  · intro h
    change imageHead 0 (imageSource v) = 0 at h
    rw [imageHead_source] at h
    have hv : v ∈ LinearMap.ker sourceHead := h
    rw [← zeroSourceDifferential_exact] at hv
    obtain ⟨w, hw⟩ := hv
    exact ⟨(imageLeft w.1, imageRight w.2),
      (imageMiddle_coords w).trans (congrArg imageSource hw)⟩

theorem imageHead_sink (z : ℂ) :
    imageHead 3 (imageSink z) =
      (show DiagonalSimple _ (imageDiagonal 0 3) from z) :=
  familyDiagonal_coords 0 3 (sinkColumn z)

theorem imageHead_sink_bijective : Function.Bijective (imageHead 3) := by
  constructor
  · intro x y h
    obtain ⟨z, rfl⟩ := imageSink_surjective x
    obtain ⟨w, rfl⟩ := imageSink_surjective y
    rw [imageHead_sink, imageHead_sink] at h
    exact congrArg imageSink (show z = w from h)
  · intro z
    exact ⟨imageSink z, imageHead_sink z⟩

/-- Degree zero is the quotient of the source column by the image
of the extended degree-one differential. -/
noncomputable def extendedDegreeZero :
    (ImageColumn 0 ⧸ LinearMap.range imageMiddleDifferential) ≃ₗ[imageAlgebra (0 : ℂ)]
      DiagonalSimple _ (imageDiagonal 0 0) :=
  (Submodule.quotEquivOfEq _ _ imageMiddle_exact).trans
    ((imageHead 0).quotKerEquivOfSurjective imageHead_source_surjective)

/-- The entire degree-two column survives, with zero boundaries, and is
identified as a module with the sink simple. -/
noncomputable def extendedDegreeTwo :
    ImageColumn 3 ≃ₗ[imageAlgebra (0 : ℂ)] DiagonalSimple _ (imageDiagonal 0 3) :=
  LinearEquiv.ofBijective (imageHead 3) imageHead_sink_bijective

end Incidence.DiamondRepresentation
