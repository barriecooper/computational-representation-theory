module

public import Incidence.DiamondSourceResolution
public import Mathlib.Algebra.Module.Projective

@[expose] public section

namespace Incidence.DiamondRepresentation

/-- The regular left submodule consisting of the elements fixed by right
multiplication by a vertex idempotent. -/
def regularColumn {A : Type*} [Ring A] (e : A) : Submodule A A :=
  LinearMap.ker (LinearMap.mulRight A e - LinearMap.id)

theorem mem_regularColumn {A : Type*} [Ring A] (e x : A) :
    x ∈ regularColumn e ↔ x * e = x := by
  change x * e - x = 0 ↔ _
  exact sub_eq_zero

def regularProjection {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    A →ₗ[A] regularColumn e :=
  (LinearMap.mulRight A e).codRestrict _ (fun x =>
    (mem_regularColumn e (x * e)).2 (by rw [mul_assoc, he]))

theorem regularProjection_split {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    (regularProjection e he).comp (regularColumn e).subtype = LinearMap.id := by
  ext x
  exact (mem_regularColumn _ _).1 x.property

theorem regularColumn_projective {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    Module.Projective A (regularColumn e) :=
  Module.Projective.of_split _ _ (regularProjection_split e he)

/-- Right multiplication on regular columns is linear over the algebra. -/
def columnRightMul {A : Type*} [Ring A] {e f : A} (k : A) (hk : k * f = k) :
    regularColumn e →ₗ[A] regularColumn f :=
  ((LinearMap.mulRight A k).comp (regularColumn e).subtype).codRestrict _ (fun x =>
    (mem_regularColumn f (x.val * k)).2 (by rw [mul_assoc, hk]))

@[simp] theorem columnRightMul_val {A : Type*} [Ring A] {e f : A}
    (k : A) (hk : k * f = k) (x : regularColumn e) :
    (columnRightMul k hk x).val = x.val * k := rfl

def vertexCoordinates (i : Fin 4) : QuotientCoordinates ℂ := (Pi.single i 1, 0, 0)

def familyVertex (a : ℂ) (i : Fin 4) : familyQuotient a :=
  familyLinear a (vertexCoordinates i)

def zeroVertex (i : Fin 4) : imageAlgebra (0 : ℂ) :=
  comparison 0 (familyVertex 0 i)

theorem vertexCoordinates_named :
    vertexCoordinates 0 = sourceColumn ![1, 0, 0, 0] ∧
    vertexCoordinates 1 = leftColumn ![1, 0] ∧
    vertexCoordinates 2 = rightColumn ![1, 0] ∧
    vertexCoordinates 3 = sinkColumn 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    all_goals try fin_cases i
    all_goals simp [vertexCoordinates, sourceColumn, leftColumn, rightColumn, sinkColumn]

theorem familyVertex_mul (a : ℂ) (i j : Fin 4) :
    familyVertex a i * familyVertex a j = if i = j then familyVertex a i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    rw [familyVertex, ← familyLinear_mul]
    congr 1
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
    · by_cases hk : k = i <;> simp [familyProduct, vertexCoordinates, Pi.single_apply, hk]
    · simp [familyProduct, vertexCoordinates]
    · simp [familyProduct, vertexCoordinates]
  · rw [ite_eq_right h, familyVertex, familyVertex, ← familyLinear_mul, ← map_zero (familyLinear a)]
    congr 1
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) ?_)
    · by_cases hk : k = i
      · have hj : k ≠ j := fun he => h (hk.symm.trans he)
        simp [familyProduct, vertexCoordinates, Pi.single_apply, hj]
      · simp [familyProduct, vertexCoordinates, Pi.single_apply, hk]
    · simp [familyProduct, vertexCoordinates]
    · simp [familyProduct, vertexCoordinates]

theorem familyVertex_idempotent (a : ℂ) (i : Fin 4) :
    familyVertex a i * familyVertex a i = familyVertex a i := by simp [familyVertex_mul]

theorem zeroVertex_idempotent (i : Fin 4) : zeroVertex i * zeroVertex i = zeroVertex i := by
  rw [zeroVertex, ← map_mul, familyVertex_idempotent]

theorem familyVertices_sum (a : ℂ) : ∑ i, familyVertex a i = 1 := by
  simp only [familyVertex, ← map_sum]
  have h : ∑ i, vertexCoordinates i = (1, 0, 0) := by
    rw [Fin.sum_univ_four]
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · fin_cases i <;> simp [vertexCoordinates]
    · simp [vertexCoordinates]
    · simp [vertexCoordinates]
  rw [h]
  apply Subtype.ext
  rw [familyLinear_val]
  change pairLinear a (representatives (1, 0, 0)) = 1
  have ho : representatives (1, 0, 0) = (pathsOne : PathCoordinates) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    fin_cases i <;> rfl
  rw [ho]
  exact Prod.ext (action_one _) rightEdge_one

theorem zeroVertices_sum : ∑ i, zeroVertex i = 1 := by
  simp only [zeroVertex, ← map_sum, familyVertices_sum, map_one]

theorem zeroVertex_mul (i j : Fin 4) :
    zeroVertex i * zeroVertex j = if i = j then zeroVertex i else 0 := by
  change comparison 0 (familyVertex 0 i) * comparison 0 (familyVertex 0 j) = _
  rw [← map_mul, familyVertex_mul]
  by_cases h : i = j <;> simp [h, zeroVertex]

abbrev FamilyColumn (a : ℂ) (i : Fin 4) := regularColumn (familyVertex a i)
abbrev ImageColumn (i : Fin 4) := regularColumn (zeroVertex i)

theorem familyColumn_projective (a : ℂ) (i : Fin 4) :
    Module.Projective (familyQuotient a) (FamilyColumn a i) :=
  regularColumn_projective _ (familyVertex_idempotent a i)

theorem imageColumn_projective (i : Fin 4) :
    Module.Projective (imageAlgebra (0 : ℂ)) (ImageColumn i) :=
  regularColumn_projective _ (zeroVertex_idempotent i)

/-- The restriction of an algebra comparison to regular columns.
It is semilinear with respect to the comparison ring homomorphism. -/
def compareColumn {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (e : A) :
    regularColumn e →ₛₗ[π] regularColumn (π e) where
  toFun x := ⟨π x.val, (mem_regularColumn _ _).2 (by
    rw [← map_mul, (mem_regularColumn _ _).1 x.property])⟩
  map_add' x y := Subtype.ext (map_add π x.val y.val)
  map_smul' a x := Subtype.ext (map_mul π a x.val)

theorem compareColumn_surjective {A B : Type*} [Ring A] [Ring B] (π : A →+* B)
    (hp : Function.Surjective π) (e : A) (he : e * e = e) :
    Function.Surjective (compareColumn π e) := by
  intro y
  obtain ⟨x, hx⟩ := hp y.val
  refine ⟨regularProjection e he x, Subtype.ext ?_⟩
  change π (x * e) = y.val
  rw [map_mul, hx, (mem_regularColumn _ _).1 y.property]

/-- The idempotent generator of its regular column. -/
def columnGenerator {A : Type*} [Ring A] (e : A) (he : e * e = e) : regularColumn e :=
  ⟨e, (mem_regularColumn e e).2 he⟩

theorem column_generated {A : Type*} [Ring A] (e : A) (he : e * e = e)
    (x : regularColumn e) : x.val • columnGenerator e he = x :=
  Subtype.ext ((mem_regularColumn _ _).1 x.property)

/-- Every element of the comparison kernel on a column is itself one product
of a kernel element of the algebra with the column's generator. -/
theorem compareColumn_kernel {A B : Type*} [Ring A] [Ring B] (π : A →+* B)
    (e : A) (he : e * e = e) (x : regularColumn e) :
    compareColumn π e x = 0 ↔
      ∃ k : A, π k = 0 ∧ x = k • columnGenerator e he := by
  constructor
  · intro h
    exact ⟨x.val, congrArg Subtype.val h, (column_generated e he x).symm⟩
  · rintro ⟨k, hk, rfl⟩
    rw [map_smulₛₗ, hk, zero_smul]

/-- Universal property of scalar extension on an idempotent column,
expressed directly in terms of semilinear maps. -/
theorem compareColumn_universal {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
    [Module B M] (π : A →+* B) (hp : Function.Surjective π)
    (e : A) (he : e * e = e) (f : regularColumn e →ₛₗ[π] M) :
    ∃! g : regularColumn (π e) →ₗ[B] M, ∀ x, g (compareColumn π e x) = f x := by
  refine ⟨(LinearMap.id.smulRight (f (columnGenerator e he))).comp
    (regularColumn (π e)).subtype, ?_, ?_⟩
  · intro x
    change π x.val • f (columnGenerator e he) = f x
    rw [← map_smulₛₗ, column_generated]
  · intro g hg
    ext y
    obtain ⟨x, rfl⟩ := compareColumn_surjective π hp e he y
    change g (compareColumn π e x) = π x.val • f (columnGenerator e he)
    rw [hg, ← map_smulₛₗ, column_generated]

theorem compareColumn_rightMul {A B : Type*} [Ring A] [Ring B]
    (π : A →+* B) {e f : A} (k : A) (hk : k * f = k) (x : regularColumn e) :
    compareColumn π f (columnRightMul k hk x) =
      columnRightMul (π k) (by rw [← map_mul, hk]) (compareColumn π e x) :=
  Subtype.ext (map_mul π x.val k)

abbrev compareImageColumn (i : Fin 4) :
    FamilyColumn 0 i →ₛₗ[(comparison (0 : ℂ)).toRingHom] ImageColumn i :=
  compareColumn (comparison (0 : ℂ)).toRingHom (familyVertex 0 i)

theorem compareImageColumn_surjective (i : Fin 4) :
    Function.Surjective (compareImageColumn i) :=
  compareColumn_surjective _ (comparison_surjective (0 : ℂ)) _ (familyVertex_idempotent 0 i)

end Incidence.DiamondRepresentation
