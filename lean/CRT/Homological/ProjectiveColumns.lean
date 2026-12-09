module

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

end Incidence.DiamondRepresentation
