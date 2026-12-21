module

public import CRT.Homological.Quivers.Results.Diamond.ColumnComplex

/-!
# Comparing columns at the exceptional parameter

Specialize the family first or take the image after specialization. The comparison forgets
one coordinate on the right branch. Track the resulting relation through the two
differentials to distinguish the surviving sink column from the image of the relation.
-/

@[expose] public section

namespace Incidence.DiamondRepresentation

theorem compareFamily_eq_iff (u v : QuotientCoordinates ℂ) :
    comparison 0 (familyLinear 0 u) = comparison 0 (familyLinear 0 v) ↔
      u.1 = v.1 ∧ u.2.1 0 = v.2.1 0 ∧ u.2.1 1 = v.2.1 1 ∧
      u.2.1 2 = v.2.1 2 ∧ u.2.2 = v.2.2 := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, comparison_coords_zero_iff]
  simp [sub_eq_zero]

/-- The exceptional kernel is square-zero in the actual family algebra. -/
theorem comparison_kernel_product_zero (x y : familyQuotient (0 : ℂ))
    (hx : comparison 0 x = 0) (hy : comparison 0 y = 0) : x * y = 0 := by
  obtain ⟨c, rfl⟩ := (comparison_at_zero_kernel x).mp hx
  obtain ⟨d, rfl⟩ := (comparison_at_zero_kernel y).mp hy
  rw [← map_smul, ← map_smul, ← familyLinear_mul]
  have h : familyProduct 0 (c • terminalArrow) (d • terminalArrow : QuotientCoordinates ℂ) = 0 := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    all_goals simp [familyProduct, terminalArrow]
  rw [h, map_zero]

def imageSource (v : SourceColumn) : ImageColumn 0 := compareImageColumn 0 (familySource 0 v)
def imageLeft (v : Fin 2 → ℂ) : ImageColumn 1 := compareImageColumn 1 (familyLeft 0 v)
def imageRight (z : ℂ) : ImageColumn 2 := compareImageColumn 2 (familyRight 0 ![z, 0])
def imageSink (z : ℂ) : ImageColumn 3 := compareImageColumn 3 (familySink 0 z)

theorem imageRight_drops (v : Fin 2 → ℂ) :
    compareImageColumn 2 (familyRight 0 v) = imageRight (v 0) := by
  apply Subtype.ext
  change comparison 0 (familyLinear 0 (rightColumn v)) =
    comparison 0 (familyLinear 0 (rightColumn ![v 0, 0]))
  exact (compareFamily_eq_iff _ _).2 ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem imageSource_surjective : Function.Surjective imageSource :=
  (compareImageColumn_surjective 0).comp (familySource_surjective 0)

theorem imageLeft_surjective : Function.Surjective imageLeft :=
  (compareImageColumn_surjective 1).comp (familyLeft_surjective 0)

theorem imageRight_surjective : Function.Surjective imageRight := by
  intro x
  obtain ⟨y, rfl⟩ := compareImageColumn_surjective 2 x
  obtain ⟨v, rfl⟩ := familyRight_surjective 0 y
  exact ⟨v 0, (imageRight_drops v).symm⟩

theorem imageSink_surjective : Function.Surjective imageSink :=
  (compareImageColumn_surjective 3).comp (familySink_surjective 0)

theorem imageSource_injective : Function.Injective imageSource := by
  intro v w h
  have hh := (compareFamily_eq_iff (sourceColumn v) (sourceColumn w)).1 (congrArg Subtype.val h)
  funext i
  fin_cases i
  · exact congrFun hh.1 0
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2.2

theorem imageLeft_injective : Function.Injective imageLeft := by
  intro v w h
  have hh := (compareFamily_eq_iff (leftColumn v) (leftColumn w)).1 (congrArg Subtype.val h)
  funext i
  fin_cases i
  · exact congrFun hh.1 1
  · exact hh.2.2.2.1

theorem imageRight_injective : Function.Injective imageRight := by
  intro v w h
  exact congrFun ((compareFamily_eq_iff (rightColumn ![v, 0]) (rightColumn ![w, 0])).1
    (congrArg Subtype.val h)).1 2

theorem imageSink_injective : Function.Injective imageSink := by
  intro v w h
  exact congrFun ((compareFamily_eq_iff (sinkColumn v) (sinkColumn w)).1
    (congrArg Subtype.val h)).1 3

theorem compareImageColumn_injective_except_right {i : Fin 4} (hi : i ≠ 2) :
    Function.Injective (compareImageColumn i) := by
  fin_cases i
  · intro x y h
    obtain ⟨v, rfl⟩ := familySource_surjective 0 x
    obtain ⟨w, rfl⟩ := familySource_surjective 0 y
    rw [imageSource_injective h]
  · intro x y h
    obtain ⟨v, rfl⟩ := familyLeft_surjective 0 x
    obtain ⟨w, rfl⟩ := familyLeft_surjective 0 y
    rw [imageLeft_injective h]
  · exact (hi rfl).elim
  · intro x y h
    obtain ⟨v, rfl⟩ := familySink_surjective 0 x
    obtain ⟨w, rfl⟩ := familySink_surjective 0 y
    rw [imageSink_injective h]

def imageMiddleDifferential :
    ImageColumn 1 × ImageColumn 2 →ₗ[imageAlgebra (0 : ℂ)] ImageColumn 0 :=
  (columnRightMul (imageSource ![0, 1, 0, 0]).val
    ((mem_regularColumn _ _).1 (imageSource ![0, 1, 0, 0]).property)).coprod
  (columnRightMul (imageSource ![0, 0, 1, 0]).val
    ((mem_regularColumn _ _).1 (imageSource ![0, 0, 1, 0]).property))

/-- The comparison commutes with the differential by preservation of the
two actual products by the initial arrows. -/
theorem imageMiddle_comparison (x : FamilyColumn 0 1 × FamilyColumn 0 2) :
    compareImageColumn 0 (familyMiddleDifferential 0 x) =
      imageMiddleDifferential (compareImageColumn 1 x.1, compareImageColumn 2 x.2) := by
  apply Subtype.ext
  change comparison 0 (x.1.val * (familySource 0 ![0, 1, 0, 0]).val +
    x.2.val * (familySource 0 ![0, 0, 1, 0]).val) =
    comparison 0 x.1.val * comparison 0 (familySource 0 ![0, 1, 0, 0]).val +
      comparison 0 x.2.val * comparison 0 (familySource 0 ![0, 0, 1, 0]).val
  rw [map_add, map_mul, map_mul]

theorem imageMiddle_coords (v : ZeroMiddleColumn) :
    imageMiddleDifferential (imageLeft v.1, imageRight v.2) =
      imageSource (zeroSourceDifferential v) := by
  have h := imageMiddle_comparison (familyLeft 0 v.1, familyRight 0 ![v.2, 0])
  rw [familyMiddle_coords 0 (v.1, ![v.2, 0])] at h
  exact h.symm.trans (congrArg imageSource (by
    funext i
    fin_cases i <;> simp [sourceDifferential, zeroSourceDifferential]))

theorem imageMiddle_unique
    (f : ImageColumn 1 × ImageColumn 2 →ₗ[imageAlgebra (0 : ℂ)] ImageColumn 0)
    (h : ∀ x : FamilyColumn 0 1 × FamilyColumn 0 2,
      f (compareImageColumn 1 x.1, compareImageColumn 2 x.2) =
        compareImageColumn 0 (familyMiddleDifferential 0 x)) :
    f = imageMiddleDifferential := by
  apply LinearMap.ext
  rintro ⟨l, r⟩
  obtain ⟨v, rfl⟩ := compareImageColumn_surjective 1 l
  obtain ⟨w, rfl⟩ := compareImageColumn_surjective 2 r
  exact (h (v, w)).trans (imageMiddle_comparison (v, w))

/-- Two right columns collide precisely when their first coordinates agree. For example (0, 1)
and (0, 0) are distinct before comparison and identical afterwards. -/
theorem compareRight_eq_iff (v w : Fin 2 → ℂ) :
    compareImageColumn 2 (familyRight 0 v) = compareImageColumn 2 (familyRight 0 w) ↔
      v 0 = w 0 := by
  rw [imageRight_drops, imageRight_drops, imageRight_injective.eq_iff]

/-- The relation is sent to zero by comparison, even though the sink
column itself survives the quotient. -/
theorem relation_maps_to_zero (z : FamilyColumn 0 3) :
    (compareImageColumn 1 (familyRelationDifferential 0 z).1,
      compareImageColumn 2 (familyRelationDifferential 0 z).2) = 0 := by
  obtain ⟨w, rfl⟩ := familySink_surjective 0 z
  rw [familyRelation_coords]
  apply Prod.ext <;> apply Subtype.ext
  · change comparison 0 (familyLinear 0 (leftColumn ![0, 0 * w])) = 0
    exact (comparison_coords_zero_iff 0 _).2
      (by simp [leftColumn, show (![0, 0, 0, 0] : Fin 4 → ℂ) = 0 by
        funext i; fin_cases i <;> rfl])
  · change comparison 0 (familyLinear 0 (rightColumn ![0, w])) = 0
    exact (comparison_coords_zero_iff 0 _).2
      (by simp [rightColumn, show (![0, 0, 0, 0] : Fin 4 → ℂ) = 0 by
        funext i; fin_cases i <;> rfl])

theorem imageMiddle_injective : Function.Injective imageMiddleDifferential := by
  intro x y h
  obtain ⟨v, hv⟩ := imageLeft_surjective x.1
  obtain ⟨w, hw⟩ := imageRight_surjective x.2
  obtain ⟨v', hv'⟩ := imageLeft_surjective y.1
  obtain ⟨w', hw'⟩ := imageRight_surjective y.2
  rw [show x = (imageLeft v, imageRight w) from Prod.ext hv.symm hw.symm,
    show y = (imageLeft v', imageRight w') from Prod.ext hv'.symm hw'.symm] at h ⊢
  rw [imageMiddle_coords (v, w), imageMiddle_coords (v', w')] at h
  have h' := zeroSourceDifferential_injective (imageSource_injective h)
  have hv : v = v' := congrArg Prod.fst h'
  have hw'' : w = w' := congrArg Prod.snd h'
  rw [hv, hw'']

/-- The degree-two differential after extending scalars is the zero map.
The commuting comparison and surjectivity force this map uniquely. -/
def extendedRelation :
    ImageColumn 3 →ₗ[imageAlgebra (0 : ℂ)] ImageColumn 1 × ImageColumn 2 := 0

theorem extendedRelation_unique
    (f : ImageColumn 3 →ₗ[imageAlgebra (0 : ℂ)] ImageColumn 1 × ImageColumn 2)
    (h : ∀ z, f (compareImageColumn 3 z) =
      (compareImageColumn 1 (familyRelationDifferential 0 z).1,
        compareImageColumn 2 (familyRelationDifferential 0 z).2)) :
    f = extendedRelation := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := compareImageColumn_surjective 3 z
  exact h x |>.trans (relation_maps_to_zero x)

theorem extended_degree_two : LinearMap.ker extendedRelation = ⊤ := LinearMap.ker_zero

/-- After comparison the middle differential still has zero kernel and the relation maps to zero.
Exactness here is compatible with a defect one degree higher. -/
theorem extended_degree_one :
    LinearMap.range extendedRelation = LinearMap.ker imageMiddleDifferential := by
  change LinearMap.range (0 : ImageColumn 3 →ₗ[imageAlgebra (0 : ℂ)] _) = _
  rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr imageMiddle_injective]

end Incidence.DiamondRepresentation
