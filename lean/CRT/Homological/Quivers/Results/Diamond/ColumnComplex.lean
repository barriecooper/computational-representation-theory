module

public import CRT.Homological.Quivers.Results.Diamond.ProjectiveColumns

@[expose] public section

namespace Incidence.DiamondRepresentation

theorem family_extract_columns (a : ℂ) (u : QuotientCoordinates ℂ) :
    familyLinear a u * familyVertex a 0 =
      familyLinear a (sourceColumn ![u.1 0, u.2.1 0, u.2.1 1, u.2.2]) ∧
    familyLinear a u * familyVertex a 1 = familyLinear a (leftColumn ![u.1 1, u.2.1 2]) ∧
    familyLinear a u * familyVertex a 2 = familyLinear a (rightColumn ![u.1 2, u.2.1 3]) ∧
    familyLinear a u * familyVertex a 3 = familyLinear a (sinkColumn (u.1 3)) := by
  obtain ⟨v0, v1, v2, v3⟩ := vertexCoordinates_named
  obtain ⟨h0, h1, h2, h3⟩ := regular_columns a u
  exact ⟨by rw [familyVertex, ← familyLinear_mul, v0, h0],
    by rw [familyVertex, ← familyLinear_mul, v1, h1],
    by rw [familyVertex, ← familyLinear_mul, v2, h2],
    by rw [familyVertex, ← familyLinear_mul, v3, h3]⟩

def familySource (a : ℂ) (v : SourceColumn) : FamilyColumn a 0 :=
  ⟨familyLinear a (sourceColumn v), (mem_regularColumn _ _).2 (by
    rw [(family_extract_columns a (sourceColumn v)).1]
    apply congrArg (fun w => familyLinear a (sourceColumn w))
    funext i
    fin_cases i <;> rfl)⟩

def familyLeft (a : ℂ) (v : Fin 2 → ℂ) : FamilyColumn a 1 :=
  ⟨familyLinear a (leftColumn v), (mem_regularColumn _ _).2 (by
    rw [(family_extract_columns a (leftColumn v)).2.1]
    apply congrArg (fun w => familyLinear a (leftColumn w))
    funext i
    fin_cases i <;> rfl)⟩

def familyRight (a : ℂ) (v : Fin 2 → ℂ) : FamilyColumn a 2 :=
  ⟨familyLinear a (rightColumn v), (mem_regularColumn _ _).2 (by
    rw [(family_extract_columns a (rightColumn v)).2.2.1]
    apply congrArg (fun w => familyLinear a (rightColumn w))
    funext i
    fin_cases i <;> rfl)⟩

def familySink (a z : ℂ) : FamilyColumn a 3 :=
  ⟨familyLinear a (sinkColumn z), (mem_regularColumn _ _).2
    (family_extract_columns a (sinkColumn z)).2.2.2⟩

theorem familySource_surjective (a : ℂ) : Function.Surjective (familySource a) := by
  intro x
  obtain ⟨u, hu⟩ := familyLinear_surjective a x.val
  refine ⟨![u.1 0, u.2.1 0, u.2.1 1, u.2.2], Subtype.ext ?_⟩
  exact (family_extract_columns a u).1.symm.trans
    (by rw [hu, (mem_regularColumn _ _).1 x.property])

theorem familyLeft_surjective (a : ℂ) : Function.Surjective (familyLeft a) := by
  intro x
  obtain ⟨u, hu⟩ := familyLinear_surjective a x.val
  exact ⟨![u.1 1, u.2.1 2], Subtype.ext ((family_extract_columns a u).2.1.symm.trans
    (by rw [hu, (mem_regularColumn _ _).1 x.property]))⟩

theorem familyRight_surjective (a : ℂ) : Function.Surjective (familyRight a) := by
  intro x
  obtain ⟨u, hu⟩ := familyLinear_surjective a x.val
  exact ⟨![u.1 2, u.2.1 3], Subtype.ext ((family_extract_columns a u).2.2.1.symm.trans
    (by rw [hu, (mem_regularColumn _ _).1 x.property]))⟩

theorem familySink_surjective (a : ℂ) : Function.Surjective (familySink a) := by
  intro x
  obtain ⟨u, hu⟩ := familyLinear_surjective a x.val
  exact ⟨u.1 3, Subtype.ext ((family_extract_columns a u).2.2.2.symm.trans
    (by rw [hu, (mem_regularColumn _ _).1 x.property]))⟩

theorem familySource_injective (a : ℂ) : Function.Injective (familySource a) := by
  intro v w h
  have h' : sourceColumn v = sourceColumn w :=
    familyLinear_injective a (congrArg Subtype.val h)
  funext i
  fin_cases i
  · exact congrFun (congrArg Prod.fst h') 0
  · exact congrFun (congrArg (fun u : QuotientCoordinates ℂ => u.2.1) h') 0
  · exact congrFun (congrArg (fun u : QuotientCoordinates ℂ => u.2.1) h') 1
  · exact congrArg (fun u : QuotientCoordinates ℂ => u.2.2) h'

theorem familyLeft_injective (a : ℂ) : Function.Injective (familyLeft a) := by
  intro v w h
  have h' : leftColumn v = leftColumn w := familyLinear_injective a (congrArg Subtype.val h)
  funext i
  fin_cases i
  · exact congrFun (congrArg Prod.fst h') 1
  · exact congrFun (congrArg (fun u : QuotientCoordinates ℂ => u.2.1) h') 2

theorem familyRight_injective (a : ℂ) : Function.Injective (familyRight a) := by
  intro v w h
  have h' : rightColumn v = rightColumn w := familyLinear_injective a (congrArg Subtype.val h)
  funext i
  fin_cases i
  · exact congrFun (congrArg Prod.fst h') 2
  · exact congrFun (congrArg (fun u : QuotientCoordinates ℂ => u.2.1) h') 3

theorem familySink_injective (a : ℂ) : Function.Injective (familySink a) := by
  intro z w h
  have h' : sinkColumn z = sinkColumn w := familyLinear_injective a (congrArg Subtype.val h)
  exact congrFun (congrArg Prod.fst h') 3

def familyMiddleDifferential (a : ℂ) :
    FamilyColumn a 1 × FamilyColumn a 2 →ₗ[familyQuotient a] FamilyColumn a 0 :=
  (columnRightMul (familySource a ![0, 1, 0, 0]).val
    ((mem_regularColumn _ _).1 (familySource a ![0, 1, 0, 0]).property)).coprod
  (columnRightMul (familySource a ![0, 0, 1, 0]).val
    ((mem_regularColumn _ _).1 (familySource a ![0, 0, 1, 0]).property))

def familyRelationDifferential (a : ℂ) :
    FamilyColumn a 3 →ₗ[familyQuotient a] FamilyColumn a 1 × FamilyColumn a 2 :=
  (columnRightMul (familyLeft a ![0, a]).val
    ((mem_regularColumn _ _).1 (familyLeft a ![0, a]).property)).prod
  (columnRightMul (familyRight a ![0, 1]).val
    ((mem_regularColumn _ _).1 (familyRight a ![0, 1]).property))

theorem familyMiddle_coords (a : ℂ) (v : MiddleColumn) :
    familyMiddleDifferential a (familyLeft a v.1, familyRight a v.2) =
      familySource a (sourceDifferential a v) := by
  apply Subtype.ext
  change familyLinear a (leftColumn v.1) * familyLinear a (sourceColumn ![0, 1, 0, 0]) +
    familyLinear a (rightColumn v.2) * familyLinear a (sourceColumn ![0, 0, 1, 0]) = _
  rw [← familyLinear_mul, ← familyLinear_mul, ← map_add, ← sourceDifferential_right_mul]
  rfl

theorem familyRelation_coords (a z : ℂ) :
    familyRelationDifferential a (familySink a z) =
      (familyLeft a (relationDifferential a z).1, familyRight a (relationDifferential a z).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · change familyLinear a (sinkColumn z) * familyLinear a (leftColumn ![0, a]) =
      familyLinear a (leftColumn (relationDifferential a z).1)
    rw [← familyLinear_mul]
    congr 1
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · fin_cases i <;> simp [familyProduct, sinkColumn, leftColumn, relationDifferential]
    · fin_cases i <;> simp [familyProduct, sinkColumn, leftColumn, relationDifferential,
        source, target, mul_comm]
    · simp [familyProduct, sinkColumn, leftColumn]
  · change familyLinear a (sinkColumn z) * familyLinear a (rightColumn ![0, 1]) =
      familyLinear a (rightColumn (relationDifferential a z).2)
    rw [← familyLinear_mul, (relationDifferential_right_mul a z).2]

@[simp] theorem familySource_zero (a : ℂ) : familySource a 0 = 0 := by
  apply Subtype.ext
  change familyLinear a (sourceColumn 0) = 0
  rw [show sourceColumn 0 = 0 by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;>
      fin_cases i <;> rfl, map_zero]

theorem familyRelation_exact (a : ℂ) :
    LinearMap.range (familyRelationDifferential a) = LinearMap.ker (familyMiddleDifferential a) := by
  ext x
  obtain ⟨v, hv⟩ := familyLeft_surjective a x.1
  obtain ⟨w, hw⟩ := familyRight_surjective a x.2
  have hx : x = (familyLeft a v, familyRight a w) := Prod.ext hv.symm hw.symm
  rw [hx]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨s, rfl⟩ := familySink_surjective a z
    rw [familyRelation_coords] at hz
    have h : relationDifferential a s = (v, w) :=
      Prod.ext (familyLeft_injective a (congrArg Prod.fst hz))
        (familyRight_injective a (congrArg Prod.snd hz))
    have hm : (v, w) ∈ LinearMap.ker (sourceDifferential a) := by
      rw [← relationDifferential_exact]
      exact ⟨s, h⟩
    change sourceDifferential a (v, w) = 0 at hm
    change familyMiddleDifferential a _ = 0
    rw [familyMiddle_coords a (v, w), hm, familySource_zero]
  · intro h
    change familyMiddleDifferential a _ = 0 at h
    rw [familyMiddle_coords a (v, w), ← familySource_zero a] at h
    have hh : (v, w) ∈ LinearMap.ker (sourceDifferential a) := familySource_injective a h
    rw [← relationDifferential_exact] at hh
    obtain ⟨z, hz⟩ := hh
    exact ⟨familySink a z, (familyRelation_coords a z).trans (by rw [hz])⟩

theorem familyRelation_injective (a : ℂ) : Function.Injective (familyRelationDifferential a) := by
  intro x y h
  obtain ⟨z, rfl⟩ := familySink_surjective a x
  obtain ⟨w, rfl⟩ := familySink_surjective a y
  rw [familyRelation_coords, familyRelation_coords] at h
  congr 1
  exact relationDifferential_injective a (Prod.ext
    (familyLeft_injective a (congrArg Prod.fst h))
    (familyRight_injective a (congrArg Prod.snd h)))

end Incidence.DiamondRepresentation
