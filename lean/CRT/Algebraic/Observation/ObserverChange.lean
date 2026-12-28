module

public import CRT.Algebraic.Observation.JetSeparation

/-!
# Changing the observer of a second jet

Use half the Hessian as the symmetric bilinear coefficient. With the
linear part fixed, `normalClass` detects exactly which normal changes
come from a pointed target jet tangent to the identity.
-/

@[expose] public section
noncomputable section
namespace Incidence.Jet
open LinearMap
variable {W Y Z U : Type} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup U] [Module ℂ U]

/-- Bilinear coefficients before imposing symmetry. -/
abbrev Coeff (W Y : Type) [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] :=
  W →ₗ[ℂ] W →ₗ[ℂ] Y

/-- Pull both arguments through the same linear channel. -/
def pull (Q : Coeff Y Z) (L : W →ₗ[ℂ] Y) : Coeff W Z :=
  LinearMap.mk₂ ℂ (fun x y => Q (L x) (L y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The quadratic coefficient of the composite with observer (A,B). -/
def change (L : W →ₗ[ℂ] Y) (Q : Coeff W Y) (A : Y →ₗ[ℂ] Z) (B : Coeff Y Z) :
    Coeff W Z :=
  LinearMap.mk₂ ℂ (fun x y => A (Q x y) + B (L x) (L y))
    (by intros; simp; abel) (by intros; simp [smul_add])
    (by intros; simp; abel) (by intros; simp [smul_add])

/-- Parenthesization of successive recodings does not affect the second jet. -/
theorem change_assoc (L : W →ₗ[ℂ] Y) (Q : Coeff W Y) (A : Y →ₗ[ℂ] Z)
    (B : Coeff Y Z) (C : Z →ₗ[ℂ] U) (D : Coeff Z U) :
    change (A.comp L) (change L Q A B) C D =
      change L Q (C.comp A) (change A B C D) := by
  ext x y
  simp [change,add_assoc]

/-- A linear generalized inverse need only split the image. -/
theorem sectionOnImage (L : W →ₗ[ℂ] Y) :
    ∃ R : Y →ₗ[ℂ] W, ∀ x, L (R (L x)) = L x := by
  obtain ⟨s,h⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨R,e⟩ := LinearMap.exists_extend s
  refine ⟨R,fun x => ?_⟩
  have a : R (L x) = s (L.rangeRestrict x) := LinearMap.congr_fun e (L.rangeRestrict x)
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun h (L.rangeRestrict x))

/-- Vanishing on one kernel factor suffices by symmetry. This particular
extension uses the original output space, so no quotient lift is needed. -/
theorem extendNormal (L : W →ₗ[ℂ] Y) (F : Coeff W Y)
    (sym : ∀ x y, F x y = F y x) (R : Y →ₗ[ℂ] W) (sec : ∀ x, L (R (L x)) = L x)
    (h : ∀ x, L x = 0 → ∀ y, (range L).mkQ (F x y) = 0) (x y : W) :
    (range L).mkQ (F x y) = (range L).mkQ (pull F R (L x) (L y)) := by
  have step (a b : W) : (range L).mkQ (F a b) = (range L).mkQ (F (R (L a)) b) := by
    have t := h (a - R (L a)) (by rw [map_sub,sec,sub_self]) b
    simpa [map_sub,sub_eq_zero] using t
  change _ = (range L).mkQ (F (R (L x)) (R (L y)))
  rw [step x y,sym (R (L x)) y,step y,sym (R (L y))]

/-- Complete invariant for the difference of two symmetric coefficients.
The output of the observer correction is taken modulo the velocity image. -/
theorem normalClass (L : W →ₗ[ℂ] Y) (F : Coeff W Y) (sym : ∀ x y, F x y = F y x) :
    (∃ B : Coeff Y Y, (∀ u v, B u v = B v u) ∧ ∀ x y,
      (range L).mkQ (F x y) = (range L).mkQ (B (L x) (L y))) ↔
    ∀ x, L x = 0 → ∀ y, (range L).mkQ (F x y) = 0 := by
  constructor
  · rintro ⟨B,_,e⟩ x hx y
    simp [e,hx]
  · intro h
    obtain ⟨R,s⟩ := sectionOnImage L
    exact ⟨pull F R,fun u v => sym _ _,extendNormal L F sym R s h⟩

/-- An injective velocity permits even the whole quadratic term to be
cancelled by a target jet with identity derivative. -/
theorem flatten (L : W →ₗ[ℂ] Y) (inj : Function.Injective L)
    (Q : Coeff W Y) (sym : ∀ x y, Q x y = Q y x) :
    ∃ B : Coeff Y Y, (∀ x y, B x y = B y x) ∧ change L Q LinearMap.id B = 0 := by
  obtain ⟨R,h⟩ := sectionOnImage L
  have e (x : W) : R (L x) = x := inj (h x)
  refine ⟨-pull Q R,fun x y => congrArg Neg.neg (sym (R x) (R y)),?_⟩
  ext x y
  simp [change,pull,e]

/-- Identity recoding leaves the second coefficient unchanged. -/
theorem unchanged (L : W →ₗ[ℂ] Y) (Q : Coeff W Y) :
    change L Q LinearMap.id 0 = Q := by
  ext x y
  simp [change]

/-- Acceleration drops out after composition even when the new linear
observation is lossy. The bilinear correction remains in the quotient. -/
theorem normalChange (L : W →ₗ[ℂ] Y) (Q : Coeff W Y) (A : Y →ₗ[ℂ] Z)
    (B : Coeff Y Z) (v a : W) :
    (range (A.comp L)).mkQ (A (Q v v + L a) + B (L v) (L v)) =
      (range (A.comp L)).mkQ (change L Q A B v v) := by
  rw [map_add A,add_right_comm]
  exact normal (A.comp L) (change L Q A B v v) a

/-- A single mixed value outside the velocity image obstructs every
identity-linear target correction, even if all pure kernel squares vanish. -/
theorem mixedObstruction (L : W →ₗ[ℂ] Y) (F : Coeff W Y)
    {x y : W} (hx : L x = 0) (hy : F x y ∉ range L) (B : Coeff Y Y) :
    (range L).mkQ (F x y) ≠ (range L).mkQ (B (L x) (L y)) := by
  simp only [hx,map_zero,LinearMap.zero_apply]
  exact fun e => hy ((Submodule.Quotient.mk_eq_zero _).mp e)

end Incidence.Jet
