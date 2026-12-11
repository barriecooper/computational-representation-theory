module

public import CRT.Algebraic.Deformation.Lifting.HigherDescent

@[expose] public section

namespace Incidence.Linearized.OverlapComplex

variable {R X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y'] [AddCommGroup Z'] [Module R Z']
  [AddCommGroup X''] [Module R X''] [AddCommGroup Y''] [Module R Y''] [AddCommGroup Z''] [Module R Z'']
variable {S : OverlapComplex R X Y Z} {T : OverlapComplex R X' Y' Z'}
  {U : OverlapComplex R X'' Y'' Z''}

abbrev Z1 (S : OverlapComplex R X Y Z) := LinearMap.ker S.d₁

def boundary (S : OverlapComplex R X Y Z) : X →ₗ[R] S.Z1 :=
  S.d₀.codRestrict _ fun x => LinearMap.mem_ker.mpr (LinearMap.congr_fun S.square x)

abbrev H1 (S : OverlapComplex R X Y Z) := S.Z1 ⧸ LinearMap.range S.boundary

structure Hom (S : OverlapComplex R X Y Z) (T : OverlapComplex R X' Y' Z') where
  f₀ : X →ₗ[R] X'
  f₁ : Y →ₗ[R] Y'
  f₂ : Z →ₗ[R] Z'
  map₀ : T.d₀.comp f₀ = f₁.comp S.d₀
  map₁ : T.d₁.comp f₁ = f₂.comp S.d₁

def Hom.cocycles (f : Hom S T) : S.Z1 →ₗ[R] T.Z1 :=
  (f.f₁.comp S.Z1.subtype).codRestrict _ fun y => by
    apply LinearMap.mem_ker.mpr
    change T.d₁ (f.f₁ y.val) = 0
    have hy := LinearMap.mem_ker.mp y.property
    have h := LinearMap.congr_fun f.map₁ y.val
    change T.d₁ (f.f₁ y.val) = f.f₂ (S.d₁ y.val) at h
    rw [h, hy, map_zero]

theorem Hom.cocycles_boundary (f : Hom S T) (x : X) :
    f.cocycles (S.boundary x) = T.boundary (f.f₀ x) :=
  Subtype.ext (LinearMap.congr_fun f.map₀ x).symm

def Hom.h1 (f : Hom S T) : S.H1 →ₗ[R] T.H1 :=
  (LinearMap.range S.boundary).liftQ ((LinearMap.range T.boundary).mkQ.comp f.cocycles)
    (fun z ⟨x, hx⟩ => by
      rw [← hx]
      change Submodule.Quotient.mk (p := LinearMap.range T.boundary) (f.cocycles (S.boundary x)) = 0
      rw [f.cocycles_boundary]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _))

@[simp] theorem Hom.h1_mk (f : Hom S T) (z : S.Z1) :
    f.h1 ((LinearMap.range S.boundary).mkQ z) =
      (LinearMap.range T.boundary).mkQ (f.cocycles z) := rfl

def Hom.id (S : OverlapComplex R X Y Z) : Hom S S :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id, rfl, rfl⟩

def Hom.comp (g : Hom T U) (f : Hom S T) : Hom S U where
  f₀ := g.f₀.comp f.f₀
  f₁ := g.f₁.comp f.f₁
  f₂ := g.f₂.comp f.f₂
  map₀ := by rw [← LinearMap.comp_assoc, g.map₀, LinearMap.comp_assoc, f.map₀, ← LinearMap.comp_assoc]
  map₁ := by rw [← LinearMap.comp_assoc, g.map₁, LinearMap.comp_assoc, f.map₁, ← LinearMap.comp_assoc]

theorem Hom.h1_comp (g : Hom T U) (f : Hom S T) :
    (g.comp f).h1 = g.h1.comp f.h1 := by
  apply (LinearMap.range S.boundary).quot_hom_ext
  intro z
  rfl

theorem Hom.h1_id (S : OverlapComplex R X Y Z) : (Hom.id S).h1 = LinearMap.id := by
  apply (LinearMap.range S.boundary).quot_hom_ext
  intro z
  rfl

/-- The degree-one chain homotopy identity, in both adjacent degrees,
suffices for equality of the induced maps in degree one. -/
theorem Hom.h1_homotopic (f g : Hom S T) (h₁ : Y →ₗ[R] X') (h₂ : Z →ₗ[R] Y')
    (h : f.f₁ - g.f₁ = T.d₀.comp h₁ + h₂.comp S.d₁) : f.h1 = g.h1 := by
  apply (LinearMap.range S.boundary).quot_hom_ext
  intro z
  change (LinearMap.range T.boundary).mkQ (f.cocycles z) =
    (LinearMap.range T.boundary).mkQ (g.cocycles z)
  apply sub_eq_zero.mp
  rw [← map_sub]
  change Submodule.Quotient.mk (p := LinearMap.range T.boundary) (f.cocycles z - g.cocycles z) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨h₁ z.val, Subtype.ext ?_⟩
  have hz := LinearMap.congr_fun h z.val
  change f.f₁ z.val - g.f₁ z.val = T.d₀ (h₁ z.val) + h₂ (S.d₁ z.val) at hz
  rw [LinearMap.mem_ker.mp z.property, map_zero, add_zero] at hz
  exact hz.symm

end Incidence.Linearized.OverlapComplex
