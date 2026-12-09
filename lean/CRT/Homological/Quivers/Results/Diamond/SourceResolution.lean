module

public import CRT.Homological.Quivers.Results.Diamond.ImageAlgebra

@[expose] public section

namespace Incidence.DiamondRepresentation

abbrev SourceColumn := Fin 4 → ℂ
abbrev MiddleColumn := (Fin 2 → ℂ) × (Fin 2 → ℂ)
abbrev ZeroMiddleColumn := (Fin 2 → ℂ) × ℂ

def sourceAction (a : ℂ) (u : QuotientCoordinates ℂ) (v : SourceColumn) : SourceColumn :=
  ![u.1 0 * v 0, u.1 1 * v 1 + u.2.1 0 * v 0,
    u.1 2 * v 2 + u.2.1 1 * v 0,
    u.1 3 * v 3 + u.2.1 2 * v 1 - a * (u.2.1 3 * v 2) + u.2.2 * v 0]

def middleAction (u : QuotientCoordinates ℂ) (v : MiddleColumn) : MiddleColumn :=
  (![u.1 1 * v.1 0, u.1 3 * v.1 1 + u.2.1 2 * v.1 0],
    ![u.1 2 * v.2 0, u.1 3 * v.2 1 + u.2.1 3 * v.2 0])

def sourceColumn (v : SourceColumn) : QuotientCoordinates ℂ :=
  (![v 0, 0, 0, 0], ![v 1, v 2, 0, 0], v 3)

def leftColumn (v : Fin 2 → ℂ) : QuotientCoordinates ℂ :=
  (![0, v 0, 0, 0], ![0, 0, v 1, 0], 0)

def rightColumn (v : Fin 2 → ℂ) : QuotientCoordinates ℂ :=
  (![0, 0, v 0, 0], ![0, 0, 0, v 1], 0)

def sinkColumn (z : ℂ) : QuotientCoordinates ℂ :=
  (![0, 0, 0, z], 0, 0)

theorem source_column_mul (a : ℂ) (u : QuotientCoordinates ℂ) (v : SourceColumn) :
    familyProduct a u (sourceColumn v) = sourceColumn (sourceAction a u v) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i <;> simp [familyProduct, sourceColumn, sourceAction]
  · fin_cases i <;> simp [familyProduct, sourceColumn, sourceAction, source, target]
  · rfl

theorem middle_columns_mul (a : ℂ) (u : QuotientCoordinates ℂ) (v : MiddleColumn) :
    familyProduct a u (leftColumn v.1) = leftColumn (middleAction u v).1 ∧
    familyProduct a u (rightColumn v.2) = rightColumn (middleAction u v).2 := by
  constructor <;> refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  all_goals first | (fin_cases i <;> simp [familyProduct, leftColumn, rightColumn,
    middleAction, source, target]) | simp [familyProduct, leftColumn, rightColumn]

theorem sink_column_mul (a : ℂ) (u : QuotientCoordinates ℂ) (z : ℂ) :
    familyProduct a u (sinkColumn z) = sinkColumn (u.1 3 * z) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i <;> simp [familyProduct, sinkColumn]
  · fin_cases i <;> simp [familyProduct, sinkColumn, source]
  · simp [familyProduct, sinkColumn]

/-- Right multiplication by the four vertex idempotents extracts the regular
columns in the same coordinates used for the exact sequence. -/
theorem regular_columns (a : ℂ) (u : QuotientCoordinates ℂ) :
    familyProduct a u (sourceColumn ![1, 0, 0, 0]) =
        sourceColumn ![u.1 0, u.2.1 0, u.2.1 1, u.2.2] ∧
    familyProduct a u (leftColumn ![1, 0]) = leftColumn ![u.1 1, u.2.1 2] ∧
    familyProduct a u (rightColumn ![1, 0]) = rightColumn ![u.1 2, u.2.1 3] ∧
    familyProduct a u (sinkColumn 1) = sinkColumn (u.1 3) := by
  have h := middle_columns_mul a u (![1, 0], ![1, 0])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sourceAction] using source_column_mul a u ![1, 0, 0, 0]
  · simpa [middleAction] using h.1
  · simpa [middleAction] using h.2
  · simpa using sink_column_mul a u 1

def sourceHead : SourceColumn →ₗ[ℂ] ℂ := LinearMap.proj 0

def sourceDifferential (a : ℂ) : MiddleColumn →ₗ[ℂ] SourceColumn where
  toFun v := ![0, v.1 0, v.2 0, v.1 1 - a * v.2 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp
    ring

def relationDifferential (a : ℂ) : ℂ →ₗ[ℂ] MiddleColumn where
  toFun z := (![0, a * z], ![0, z])
  map_add' z w := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    all_goals fin_cases i <;> simp [mul_add]
  map_smul' c z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    all_goals fin_cases i <;> simp
    ring

/-- The source differential is the sum of right multiplications by the
two initial arrows, within the actual regular columns. -/
theorem sourceDifferential_right_mul (a : ℂ) (v : MiddleColumn) :
    sourceColumn (sourceDifferential a v) =
      familyProduct a (leftColumn v.1) (sourceColumn ![0, 1, 0, 0]) +
      familyProduct a (rightColumn v.2) (sourceColumn ![0, 0, 1, 0]) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · fin_cases i <;> simp [familyProduct, sourceDifferential, sourceColumn, leftColumn, rightColumn]
  · fin_cases i <;> simp [familyProduct, sourceDifferential, sourceColumn, leftColumn, rightColumn,
      source, target]
  · simp [familyProduct, sourceDifferential, sourceColumn, leftColumn, rightColumn, sub_eq_add_neg]

theorem relationDifferential_right_mul (a z : ℂ) :
    leftColumn (relationDifferential a z).1 =
      a • familyProduct a (sinkColumn z) (leftColumn ![0, 1]) ∧
    rightColumn (relationDifferential a z).2 =
      familyProduct a (sinkColumn z) (rightColumn ![0, 1]) := by
  constructor <;> refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  all_goals first | (fin_cases i <;> simp [familyProduct, relationDifferential, sinkColumn,
    leftColumn, rightColumn, source, target]) | simp [familyProduct, sinkColumn, leftColumn, rightColumn]

theorem sourceHead_compatible (a : ℂ) (u : QuotientCoordinates ℂ) (v : SourceColumn) :
    sourceHead (sourceAction a u v) = u.1 0 * sourceHead v := rfl

theorem sourceDifferential_compatible (a : ℂ) (u : QuotientCoordinates ℂ) (v : MiddleColumn) :
    sourceDifferential a (middleAction u v) = sourceAction a u (sourceDifferential a v) := by
  funext i
  fin_cases i <;> simp [sourceDifferential, middleAction, sourceAction]
  ring

theorem relationDifferential_compatible (a : ℂ) (u : QuotientCoordinates ℂ) (z : ℂ) :
    relationDifferential a (u.1 3 * z) = middleAction u (relationDifferential a z) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  all_goals fin_cases i <;> simp [relationDifferential, middleAction]
  ring

theorem sourceHead_surjective : Function.Surjective sourceHead := by
  intro z
  exact ⟨![z, 0, 0, 0], rfl⟩

theorem sourceDifferential_exact (a : ℂ) :
    LinearMap.range (sourceDifferential a) = LinearMap.ker sourceHead := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hv
    change v 0 = 0 at hv
    refine ⟨(![v 1, v 3], ![v 2, 0]), funext fun i => ?_⟩
    fin_cases i <;> simp [sourceDifferential, hv]

theorem relationDifferential_exact (a : ℂ) :
    LinearMap.range (relationDifferential a) = LinearMap.ker (sourceDifferential a) := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    change sourceDifferential a (relationDifferential a z) = 0
    funext i
    fin_cases i <;> simp [sourceDifferential, relationDifferential]
  · intro hv
    change sourceDifferential a v = 0 at hv
    have h1 : v.1 0 = 0 := congrFun hv 1
    have h2 : v.2 0 = 0 := congrFun hv 2
    have h3 : v.1 1 - a * v.2 1 = 0 := congrFun hv 3
    refine ⟨v.2 1, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · fin_cases i
      · exact h1.symm
      · exact (sub_eq_zero.mp h3).symm
    · fin_cases i
      · exact h2.symm
      · rfl

theorem relationDifferential_injective (a : ℂ) : Function.Injective (relationDifferential a) :=
  fun _ _ h => congrFun (congrArg Prod.snd h) 1

def zeroMiddleAction (u : ZeroCoordinates) (v : ZeroMiddleColumn) : ZeroMiddleColumn :=
  (![u.1 1 * v.1 0, u.1 3 * v.1 1 + u.2.1 2 * v.1 0], u.1 2 * v.2)

def zeroSourceDifferential : ZeroMiddleColumn →ₗ[ℂ] SourceColumn where
  toFun v := ![0, v.1 0, v.2, v.1 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

theorem zeroMiddle_columns_mul (u : ZeroCoordinates) (v : ZeroMiddleColumn) :
    familyProduct 0 (zeroEmbed u) (leftColumn v.1) =
      leftColumn (zeroMiddleAction u v).1 ∧
    familyProduct 0 (zeroEmbed u) (rightColumn ![v.2, 0]) =
      rightColumn ![(zeroMiddleAction u v).2, 0] := by
  have h := middle_columns_mul 0 (zeroEmbed u) (v.1, ![v.2, 0])
  exact ⟨h.1, by simpa [middleAction, zeroEmbed, zeroMiddleAction] using h.2⟩

theorem zeroSourceDifferential_right_mul (v : ZeroMiddleColumn) :
    sourceColumn (zeroSourceDifferential v) =
      familyProduct 0 (leftColumn v.1) (sourceColumn ![0, 1, 0, 0]) +
      familyProduct 0 (rightColumn ![v.2, 0]) (sourceColumn ![0, 0, 1, 0]) := by
  have h := sourceDifferential_right_mul 0 (v.1, ![v.2, 0])
  simpa [sourceColumn, sourceDifferential, zeroSourceDifferential] using h

theorem zeroSourceDifferential_compatible (u : ZeroCoordinates) (v : ZeroMiddleColumn) :
    zeroSourceDifferential (zeroMiddleAction u v) =
      sourceAction 0 (zeroEmbed u) (zeroSourceDifferential v) := by
  funext i
  fin_cases i <;> simp [zeroSourceDifferential, zeroMiddleAction, sourceAction, zeroEmbed]

theorem zeroSourceDifferential_exact :
    LinearMap.range zeroSourceDifferential = LinearMap.ker sourceHead := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro hv
    change v 0 = 0 at hv
    refine ⟨(![v 1, v 3], v 2), funext fun i => ?_⟩
    fin_cases i <;> simp [zeroSourceDifferential, hv]

theorem zeroSourceDifferential_injective : Function.Injective zeroSourceDifferential := by
  intro v w h
  refine Prod.ext (funext fun i => ?_) (congrFun h 2)
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 3

end Incidence.DiamondRepresentation
