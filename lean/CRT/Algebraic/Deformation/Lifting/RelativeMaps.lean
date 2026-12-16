module

public import CRT.Algebraic.Deformation.Lifting.RelativeHodge

/-! # Naturality and the extra requirement for transporting harmonic representatives -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [AddCommGroup X] [Module K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

variable {U V : Type} [AddCommGroup U] [Module K U] [NormedAddCommGroup V]
  [InnerProductSpace K V] [FiniteDimensional K V]
  (b : U →ₗ[K] V) (T : Submodule K U)
  (f : X →ₗ[K] U) (g : Y →ₗ[K] V)
  (square : ∀ x, b (f x) = g (d x)) (plane : ∀ x ∈ S, f x ∈ T)

def restrictMap (square : ∀ x, b (f x) = g (d x)) (plane : ∀ x ∈ S, f x ∈ T) :
    (Y ⧸ S.map d) →ₗ[K] V ⧸ T.map b :=
  (S.map d).mapQ _ g (by rintro _ ⟨x,h,rfl⟩; exact ⟨_,plane x h,square x⟩)

def defectMap (square : ∀ x, b (f x) = g (d x)) (plane : ∀ x ∈ S, f x ∈ T) :
    (X ⧸ (S ⊔ ker d)) →ₗ[K] U ⧸ (T ⊔ ker b) :=
  (S ⊔ ker d).mapQ _ f (by
    intro x hx
    obtain ⟨s,h,e⟩ := (lost d S x).mpr hx
    exact (lost b T (f x)).mp ⟨_,plane s h,by rw [square,square,e]⟩)

def freeMap (square : ∀ x, b (f x) = g (d x)) :
    (Y ⧸ range d) →ₗ[K] V ⧸ range b :=
  (range d).mapQ _ g (by rintro _ ⟨x,rfl⟩; exact ⟨_,square x⟩)

omit [FiniteDimensional K Y] [FiniteDimensional K V] in
include square plane in
theorem natural :
    (restrictMap d S b T f g square plane).comp (send d S) =
      (send b T).comp (defectMap d S b T f g square plane) ∧
    (freeMap d b f g square).comp (forget d S) =
      (forget b T).comp (restrictMap d S b T f g square plane) := by
  constructor
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact congrArg (T.map b).mkQ (square x).symm
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ y => rfl

/-- Once boundaries go to boundaries, harmonic transport commutes
exactly when the orthogonal complements go to orthogonal complements. -/
theorem project_iff (A : Submodule K Y) (B : Submodule K V) (h : ∀ x ∈ A, g x ∈ B) :
    (∀ y, Bᗮ.starProjection (g y) = g (Aᗮ.starProjection y)) ↔ ∀ y ∈ Aᗮ, g y ∈ Bᗮ := by
  constructor
  · intro e y hy
    exact Submodule.starProjection_eq_self_iff.mp (by rw [e,
      Submodule.starProjection_eq_self_iff.mpr hy])
  intro e y
  apply Submodule.eq_starProjection_of_mem_orthogonal (e _ (Aᗮ.starProjection_apply_mem y))
  rw [Submodule.starProjection_orthogonal_val,map_sub,sub_sub_cancel,Submodule.orthogonal_orthogonal]
  exact h _ (A.starProjection_apply_mem y)

include square plane in
theorem split_natural (old : ∀ y ∈ (range d)ᗮ, g y ∈ (range b)ᗮ)
    (new : ∀ y ∈ (S.map d)ᗮ, g y ∈ (T.map b)ᗮ) (y : Y) :
    (extra b T).starProjection (g y) = g ((extra d S).starProjection y) := by
  have a := (project_iff g (range d) (range b)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,square x⟩)).mpr old y
  have c := (project_iff g (S.map d) (T.map b)
    (by rintro _ ⟨x,h,rfl⟩; exact ⟨_,plane x h,square x⟩)).mpr new y
  rw [nested (image_le d S),nested (image_le b T),a,map_add] at c
  exact add_left_cancel c

end Incidence.Relative
