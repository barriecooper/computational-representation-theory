module

public import CRT.Algebraic.Deformation.Lifting.RelativeHodge

/-! # Actual restricted complexes and their Laplacians -/

@[expose] public section
noncomputable section
namespace Incidence.Linearized.OverlapComplex
open LinearMap Relative
open scoped InnerProductSpace

variable {K X Y Z : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [NormedAddCommGroup Y] [InnerProductSpace K Y] [NormedAddCommGroup Z] [InnerProductSpace K Z]
  (C : OverlapComplex K X Y Z) (S : Submodule K X)

def cut : OverlapComplex K S Y Z where
  d₀ := C.d₀.comp S.subtype
  d₁ := C.d₁
  square := LinearMap.ext fun x => LinearMap.congr_fun C.square x.val

def relax : Hom (C.cut S) C where
  f₀ := S.subtype
  f₁ := LinearMap.id
  f₂ := LinearMap.id
  map₀ := rfl
  map₁ := rfl

theorem cut_range : range (C.cut S).boundary = S.map C.boundary := by
  ext y
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

def cutClass : (C.cut S).H1 ≃ₗ[K] (C.Z1 ⧸ S.map C.boundary) :=
  Submodule.quotEquivOfEq _ _ (C.cut_range S)

theorem relax_apply (q : (C.cut S).H1) :
    (C.relax S).h1 q = Relative.forget C.boundary S (C.cutClass S q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ z => rfl

variable [FiniteDimensional K X] [FiniteDimensional K Y]

theorem projected (z : C.Z1) :
    (C.cut S).Harmonic.starProjection z = (S.map C.boundary)ᗮ.starProjection z :=
  congrArg (fun U : Submodule K C.Z1 => Uᗮ.starProjection z) (C.cut_range S)

theorem split_harmonic (z : C.Z1) :
    (C.cut S).Harmonic.starProjection z = C.Harmonic.starProjection z +
      (extra C.boundary S).starProjection z := by
  rw [projected]
  exact nested (image_le C.boundary S) z

theorem minimum (z : C.Z1) :
    (∃ x : S, z - C.boundary x = (C.cut S).Harmonic.starProjection z) ∧
    ‖(C.cut S).Harmonic.starProjection z‖^2 =
      ‖C.Harmonic.starProjection z‖^2 + ‖(extra C.boundary S).starProjection z‖^2 ∧
    ∀ x : S, ‖(C.cut S).Harmonic.starProjection z‖^2 ≤ ‖z - C.boundary x‖^2 := by
  have h := (C.cut S).class_minimum z
  simp only [(C.cut S).harmonicEquiv_mk z] at h
  refine ⟨h.1,?_,fun x => (h.2 x).1⟩
  rw [projected]
  exact price C.boundary S z

variable [FiniteDimensional K Z]

theorem cut_laplacian (y : Y) :
    (C.cut S).hodgeLaplacian y =
      C.d₀ (S.starProjection (adjoint C.d₀ y)) + adjoint C.d₁ (C.d₁ y) := by
  have hs (x : X) : adjoint S.subtype x = S.orthogonalProjectionOnto x := by
    apply ext_inner_left K
    intro u
    rw [adjoint_inner_right]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u x).symm
  change C.d₀ ((adjoint (C.d₀.comp S.subtype) y).val) + _ = _
  rw [adjoint_comp,comp_apply,hs]
  rfl

theorem zero_mode (z : C.Z1) :
    (C.cut S).hodgeLaplacian z.val = 0 ↔ z ∈ (S.map C.boundary)ᗮ := by
  rw [← cut_range,hodge_kernel]
  change _ ↔ z ∈ (C.cut S).Harmonic
  exact (and_iff_left (show (C.cut S).d₁ z.val = 0 from z.property)).trans
    ((C.cut S).mem_harmonic z).symm

end Incidence.Linearized.OverlapComplex
