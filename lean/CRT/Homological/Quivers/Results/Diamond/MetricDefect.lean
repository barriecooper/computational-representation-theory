module

public import CRT.Homological.Quivers.Results.Diamond.QuotientHomology
public import CRT.Algebraic.Deformation.Lifting.OverlapHodge
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Incidence.DiamondRepresentation

open Linearized

noncomputable section

abbrev FamilyMiddleMetric := EuclideanSpace ℂ (Fin 4)
abbrev ImageMiddleMetric := EuclideanSpace ℂ (Fin 3)

/-- Existing projective middle columns in orthonormal coordinates. -/
def decodeFamilyMiddle (a : ℂ) (v : FamilyMiddleMetric) :=
  (familyLeft a ![v 0,v 1], familyRight a ![v 2,v 3])

def decodeImageMiddle (v : ImageMiddleMetric) :=
  (imageLeft ![v 0,v 1], imageRight (v 2))

def relationMetric (a : ℂ) : ℂ →ₗ[ℂ] FamilyMiddleMetric where
  toFun z := WithLp.toLp 2 ![0,a*z,0,z]
  map_add' z w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c z := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

theorem relationMetric_actual (a z : ℂ) :
    decodeFamilyMiddle a (relationMetric a z) = familyRelationDifferential a (familySink a z) := by
  rw [familyRelation_coords]
  rfl

def dropTerminal : FamilyMiddleMetric →ₗ[ℂ] ImageMiddleMetric where
  toFun v := WithLp.toLp 2 ![v 0,v 1,v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem dropTerminal_actual (v : FamilyMiddleMetric) :
    decodeImageMiddle (dropTerminal v) =
      (compareImageColumn 1 (decodeFamilyMiddle 0 v).1,
        compareImageColumn 2 (decodeFamilyMiddle 0 v).2) := by
  apply Prod.ext
  · rfl
  · exact (imageRight_drops ![v 2,v 3]).symm

/-- Reverse the chain numbering locally so that the actual degree-two
sink sits in the middle position of OverlapComplex. -/
def familySinkComplex (a : ℂ) : OverlapComplex ℂ ℂ ℂ FamilyMiddleMetric :=
  ⟨0,relationMetric a,LinearMap.comp_zero _⟩

def imageSinkComplex : OverlapComplex ℂ ℂ ℂ ImageMiddleMetric :=
  ⟨0,0,LinearMap.zero_comp _⟩

theorem imageSinkComplex_actual (z : ℂ) :
    decodeImageMiddle (imageSinkComplex.d₁ z) = extendedRelation (imageSink z) := by
  change decodeImageMiddle 0 = 0
  apply Prod.ext <;> apply Subtype.ext
  · change comparison 0 (familyLinear 0 (leftColumn ![0,0])) = 0
    exact (comparison_coords_zero_iff 0 _).mpr
      (by simp [leftColumn, show (![0,0,0,0] : Fin 4 → ℂ) = 0 by
        funext i; fin_cases i <;> simp])
  · change comparison 0 (familyLinear 0 (rightColumn ![0,0])) = 0
    exact (comparison_coords_zero_iff 0 _).mpr
      (by simp [rightColumn, show (![0,0,0,0] : Fin 4 → ℂ) = 0 by
        funext i; fin_cases i <;> simp])

def sinkComparison : OverlapComplex.Hom (familySinkComplex 0) imageSinkComplex where
  f₀ := LinearMap.id
  f₁ := LinearMap.id
  f₂ := dropTerminal
  map₀ := by simp [familySinkComplex,imageSinkComplex]
  map₁ := by
    apply LinearMap.ext
    intro z
    ext i
    fin_cases i <;> simp [familySinkComplex,imageSinkComplex,dropTerminal,relationMetric]

theorem relationMetric_norm (a z : ℂ) :
    ‖relationMetric a z‖^2 = (‖a‖^2+1)*‖z‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [relationMetric,Fin.sum_univ_succ,mul_pow]
  ring

theorem family_sink_harmonic_zero (a z : ℂ) :
    (familySinkComplex a).hodgeLaplacian z = 0 ↔ z = 0 := by
  rw [(familySinkComplex a).hodge_kernel]
  constructor
  · intro h
    have h' := congrArg (fun x : FamilyMiddleMetric => x 3) h.2
    exact h'
  · rintro rfl
    simp

theorem image_sink_harmonic (z : ℂ) : imageSinkComplex.hodgeLaplacian z = 0 := by
  apply (imageSinkComplex.hodge_kernel z).2
  change LinearMap.adjoint (0 : ℂ →ₗ[ℂ] ℂ) z = 0 ∧ (0 : ℂ →ₗ[ℂ] ImageMiddleMetric) z = 0
  simp

def sinkClass : imageSinkComplex.H1 :=
  imageSinkComplex.boundary.range.mkQ ⟨1,LinearMap.mem_ker.mpr rfl⟩

theorem sinkClass_harmonic :
    ((imageSinkComplex.harmonicEquiv sinkClass).val).val = 1 := by
  rw [sinkClass,imageSinkComplex.harmonicEquiv_mk]
  let z : imageSinkComplex.Z1 := ⟨1,LinearMap.mem_ker.mpr rfl⟩
  have hz : z ∈ imageSinkComplex.Harmonic := by
    rw [imageSinkComplex.mem_harmonic]
    change LinearMap.adjoint (0 : ℂ →ₗ[ℂ] ℂ) 1 = 0
    simp
  exact congrArg Subtype.val (imageSinkComplex.Harmonic.starProjection_eq_self_iff.mpr hz)

theorem sinkClass_nonzero : sinkClass ≠ 0 := by
  intro h
  have he := sinkClass_harmonic
  rw [h,map_zero] at he
  exact zero_ne_one he

def familyMetricMiddle (a : ℂ) : FamilyMiddleMetric →ₗ[ℂ] FamilyMiddleMetric where
  toFun v := WithLp.toLp 2 ![0,v 0,v 2,v 1-a*v 3]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [mul_add]
    ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
    ring

def imageMetricMiddle : ImageMiddleMetric →ₗ[ℂ] FamilyMiddleMetric where
  toFun v := WithLp.toLp 2 ![0,v 0,v 2,v 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem familyMetricMiddle_actual (a : ℂ) (v : FamilyMiddleMetric) :
    familySource a (fun i => familyMetricMiddle a v i) =
      familyMiddleDifferential a (decodeFamilyMiddle a v) := by
  exact (familyMiddle_coords a (![v 0,v 1], ![v 2,v 3])).symm

theorem imageMetricMiddle_actual (v : ImageMiddleMetric) :
    imageSource (fun i => imageMetricMiddle v i) =
      imageMiddleDifferential (decodeImageMiddle v) := by
  exact (imageMiddle_coords (![v 0,v 1],v 2)).symm

/-- Use the degree-one position this time, so H1 measures the original
middle-column homology. The same differential occurs in the sink model. -/
def familyMiddleComplex (a : ℂ) : OverlapComplex ℂ ℂ FamilyMiddleMetric FamilyMiddleMetric where
  d₀ := relationMetric a
  d₁ := familyMetricMiddle a
  square := by
    apply LinearMap.ext
    intro z
    ext i
    fin_cases i <;> simp [relationMetric,familyMetricMiddle]

def imageMiddleComplex : OverlapComplex ℂ ℂ ImageMiddleMetric FamilyMiddleMetric :=
  ⟨0,imageMetricMiddle,LinearMap.comp_zero _⟩

def middleComparison : OverlapComplex.Hom (familyMiddleComplex 0) imageMiddleComplex where
  f₀ := LinearMap.id
  f₁ := dropTerminal
  f₂ := LinearMap.id
  map₀ := sinkComparison.map₁
  map₁ := by
    apply LinearMap.ext
    intro x
    ext i
    fin_cases i <;> simp [dropTerminal,imageMetricMiddle,familyMetricMiddle,
      familyMiddleComplex,imageMiddleComplex]

theorem family_metric_middle_exact (a : ℂ) :
    (relationMetric a).range = (familyMetricMiddle a).ker := by
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact LinearMap.congr_fun (familyMiddleComplex a).square z
  · intro hv
    have he := LinearMap.mem_ker.mp hv
    have h₀ : v 0 = 0 := congrArg (fun x : FamilyMiddleMetric => x 1) he
    have h₁ : v 2 = 0 := congrArg (fun x : FamilyMiddleMetric => x 2) he
    have h₂ : v 1-a*v 3 = 0 := congrArg (fun x : FamilyMiddleMetric => x 3) he
    refine ⟨v 3,?_⟩
    ext i
    fin_cases i
    · exact h₀.symm
    · exact (sub_eq_zero.mp h₂).symm
    · exact h₁.symm
    · rfl

theorem image_metric_middle_injective : Function.Injective imageMetricMiddle := by
  intro x y h
  ext i
  fin_cases i
  · have h₀ := congrArg (fun z : FamilyMiddleMetric => z 1) h
    exact h₀
  · have h₁ := congrArg (fun z : FamilyMiddleMetric => z 3) h
    exact h₁
  · have h₂ := congrArg (fun z : FamilyMiddleMetric => z 2) h
    exact h₂

theorem family_middle_harmonic_zero (a : ℂ) (v : FamilyMiddleMetric) :
    (familyMiddleComplex a).hodgeLaplacian v = 0 ↔ v = 0 := by
  rw [(familyMiddleComplex a).hodge_kernel]
  constructor
  · intro ⟨hA,hK⟩
    have hv : v ∈ (relationMetric a).range := by
      rw [family_metric_middle_exact]
      apply LinearMap.mem_ker.mpr
      exact hK
    obtain ⟨z,rfl⟩ := hv
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint (relationMetric a)
      (relationMetric a z) = 0 from hA,inner_zero_right]
  · rintro rfl
    simp

theorem image_middle_harmonic_zero (v : ImageMiddleMetric) :
    imageMiddleComplex.hodgeLaplacian v = 0 ↔ v = 0 := by
  rw [imageMiddleComplex.hodge_kernel]
  exact ⟨fun h => image_metric_middle_injective (h.2.trans (map_zero _).symm),fun h => by simp [h]⟩


def relationCoefficient (a : ℂ) (v : FamilyMiddleMetric) : ℂ :=
  (star a * v 1 + v 3) / (1 + (Complex.normSq a : ℂ))

theorem relation_projection (a : ℂ) (v : FamilyMiddleMetric) :
    (relationMetric a).range.starProjection v = relationMetric a (relationCoefficient a v) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _)
  apply ((relationMetric a).range.mem_orthogonal _).mpr
  rintro _ ⟨z,rfl⟩
  let c := relationCoefficient a v
  change inner ℂ (relationMetric a z) (v-relationMetric a c) = 0
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  change (v 0-0)*star (0:ℂ) + (v 1-a*c)*star (a*z) +
    (v 2-0)*star (0:ℂ) + (v 3-c)*star z = 0
  have he : (1+(Complex.normSq a : ℂ))*c = star a*v 1+v 3 := by
    have h : 0 < 1+Complex.normSq a := by linarith [Complex.normSq_nonneg a]
    have hn : (1+(Complex.normSq a:ℂ)) ≠ 0 := by exact_mod_cast h.ne'
    dsimp [c,relationCoefficient]
    field_simp
  have hr : (Complex.normSq a : ℂ) = star a*a := Complex.normSq_eq_conj_mul_self
  rw [hr] at he
  simp only [star_mul,star_zero,mul_zero,zero_add]
  linear_combination -(star z)*he

theorem exceptional_relation_projection_killed (v : FamilyMiddleMetric) :
    dropTerminal ((relationMetric 0).range.starProjection v) = 0 := by
  rw [relation_projection]
  ext i
  fin_cases i <;> simp [dropTerminal,relationMetric]


end

end Incidence.DiamondRepresentation
