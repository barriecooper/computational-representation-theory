module

public import CRT.Algebraic.Deformation.Lifting.OverlapMaps
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

namespace Incidence.Linearized.OverlapComplex

open scoped InnerProductSpace


noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
  (S : OverlapComplex 𝕜 X Y Z)

/-- The harmonic subspace of the existing cocycle space. -/
abbrev Harmonic := (LinearMap.range S.boundary)ᗮ

def hodgeLaplacian : Y →ₗ[𝕜] Y :=
  S.d₀.comp (LinearMap.adjoint S.d₀) + (LinearMap.adjoint S.d₁).comp S.d₁

theorem hodge_energy (y : Y) :
    RCLike.re ⟪y, S.hodgeLaplacian y⟫_𝕜 = ‖LinearMap.adjoint S.d₀ y‖ ^ 2 + ‖S.d₁ y‖ ^ 2 := by
  change RCLike.re ⟪y, S.d₀ (LinearMap.adjoint S.d₀ y) + LinearMap.adjoint S.d₁ (S.d₁ y)⟫_𝕜 = _
  rw [inner_add_right, ← LinearMap.adjoint_inner_left S.d₀ _ y,
    LinearMap.adjoint_inner_right S.d₁ y _,
    map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

theorem hodge_kernel (y : Y) :
    S.hodgeLaplacian y = 0 ↔ LinearMap.adjoint S.d₀ y = 0 ∧ S.d₁ y = 0 := by
  constructor
  · intro h
    have he := S.hodge_energy y
    rw [h, inner_zero_right, map_zero] at he
    have h₀ : ‖LinearMap.adjoint S.d₀ y‖ = 0 := by
      nlinarith only [he, sq_nonneg ‖S.d₁ y‖]
    have h₁ : ‖S.d₁ y‖ = 0 := by
      nlinarith only [he, sq_nonneg ‖LinearMap.adjoint S.d₀ y‖]
    exact ⟨norm_eq_zero.mp h₀, norm_eq_zero.mp h₁⟩
  · rintro ⟨h₀,h₁⟩
    change S.d₀ (LinearMap.adjoint S.d₀ y) + LinearMap.adjoint S.d₁ (S.d₁ y) = 0
    simp [h₀,h₁]

omit [FiniteDimensional 𝕜 Z] in
theorem mem_harmonic (z : S.Z1) :
    z ∈ S.Harmonic ↔ LinearMap.adjoint S.d₀ z.val = 0 := by
  constructor
  · intro h
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    have hz := (Submodule.mem_orthogonal _ _).mp h
      (S.boundary (LinearMap.adjoint S.d₀ z.val)) (LinearMap.mem_range_self _ _)
    change ⟪S.d₀ (LinearMap.adjoint S.d₀ z.val), z.val⟫_𝕜 = 0 at hz
    rwa [← LinearMap.adjoint_inner_right] at hz
  · intro h
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨x,rfl⟩
    change ⟪S.d₀ x, z.val⟫_𝕜 = 0
    rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]

/-- The inverse is the quotient map on the harmonic cocycles. -/
def harmonicEquiv : S.H1 ≃ₗ[𝕜] S.Harmonic :=
  Submodule.quotientEquivOfIsCompl _ _ (LinearMap.range S.boundary).isCompl_orthogonal

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] in
theorem harmonicEquiv_symm (h : S.Harmonic) :
    S.harmonicEquiv.symm h = (LinearMap.range S.boundary).mkQ h.val := rfl

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] in
theorem harmonicEquiv_mk (z : S.Z1) :
    S.harmonicEquiv ((LinearMap.range S.boundary).mkQ z) =
      S.Harmonic.orthogonalProjectionOnto z := by
  apply S.harmonicEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, S.harmonicEquiv_symm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hp := S.Harmonic.sub_starProjection_mem_orthogonal z
  rw [(LinearMap.range S.boundary).orthogonal_orthogonal] at hp
  exact hp

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] in
/-- Orthogonal representatives give the exact norm comparison in a fixed class. -/
theorem class_pythagoras (z : S.Z1) (x : X) :
    let h := (S.harmonicEquiv ((LinearMap.range S.boundary).mkQ z)).val
    ‖z - S.boundary x‖ ^ 2 = ‖h‖ ^ 2 + ‖z - S.boundary x - h‖ ^ 2 := by
  intro h
  have h' : h ∈ S.Harmonic :=
    (S.harmonicEquiv ((LinearMap.range S.boundary).mkQ z)).property
  have hb : z - S.boundary x - h ∈ LinearMap.range S.boundary := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have he := S.harmonicEquiv.symm_apply_apply ((LinearMap.range S.boundary).mkQ z)
    rw [S.harmonicEquiv_symm] at he
    change (LinearMap.range S.boundary).mkQ (z - S.boundary x - h) = 0
    have hz : (LinearMap.range S.boundary).mkQ (S.boundary x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self S.boundary x)
    rw [map_sub, map_sub, show (LinearMap.range S.boundary).mkQ h = _ from he,
      hz, sub_zero, sub_self]
  have ho := (Submodule.mem_orthogonal _ _).mp h' _ hb
  have he : (z - S.boundary x - h) + h = z - S.boundary x := sub_add_cancel _ _
  calc
    _ = ‖(z - S.boundary x - h) + h‖ ^ 2 := congrArg (fun u => ‖u‖ ^ 2) he.symm
    _ = _ := by
      simpa only [pow_two] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho).trans (add_comm _ _)

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] in
theorem class_minimum (z : S.Z1) :
    let h := (S.harmonicEquiv ((LinearMap.range S.boundary).mkQ z)).val
    (∃ x, z - S.boundary x = h) ∧
      ∀ x, ‖h‖^2 ≤ ‖z-S.boundary x‖^2 ∧
        (‖z-S.boundary x‖^2 = ‖h‖^2 ↔ z-S.boundary x = h) := by
  intro h
  have he : (LinearMap.range S.boundary).mkQ h = (LinearMap.range S.boundary).mkQ z := by
    rw [← S.harmonicEquiv_symm, LinearEquiv.symm_apply_apply]
  have hm : z-h ∈ LinearMap.range S.boundary := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range S.boundary).mkQ (z-h) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨x,hx⟩ := hm
  refine ⟨⟨x, by rw [hx]; abel⟩, fun u => ?_⟩
  have hp := S.class_pythagoras z u
  change ‖z-S.boundary u‖^2 = ‖h‖^2 + ‖z-S.boundary u-h‖^2 at hp
  refine ⟨by rw [hp]; exact le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  constructor
  · intro hu
    have hn : ‖z-S.boundary u-h‖ = 0 := by nlinarith only [hu,hp]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · intro hu
    rw [hp, sub_eq_zero.mpr hu, norm_zero]
    ring

/-- Every degree-one cochain splits into an exact, a harmonic and a
coexact component. The latter vanishes for cocycles. -/
theorem degree_one_decomposition (y : Y) :
    ∃ b h c : Y, b ∈ S.d₀.range ∧ S.hodgeLaplacian h = 0 ∧
      c ∈ (LinearMap.adjoint S.d₁).range ∧ y = b+h+c ∧
      ⟪b,h⟫_𝕜 = 0 ∧ ⟪b,c⟫_𝕜 = 0 ∧ ⟪h,c⟫_𝕜 = 0 := by
  let z := S.Z1.orthogonalProjectionOnto y
  let h := S.harmonicEquiv ((LinearMap.range S.boundary).mkQ z)
  obtain ⟨x,hx⟩ := (S.class_minimum z).1
  let c := y-z.val
  have hc : c ∈ S.Z1ᗮ := S.Z1.sub_starProjection_mem_orthogonal y
  have hz : z.val = S.d₀ x + h.val.val := by
    have he : z.val - S.d₀ x = h.val.val := congrArg Subtype.val hx
    exact sub_eq_iff_eq_add'.mp he
  have hh := (S.mem_harmonic h.val).mp h.property
  have hb : S.d₀ x ∈ S.Z1 := (S.boundary x).property
  refine ⟨S.d₀ x,h.val.val,c,LinearMap.mem_range_self _ _,(S.hodge_kernel _).mpr
    ⟨hh,h.val.property⟩,?_,?_,?_,(S.Z1.mem_orthogonal _).mp hc _ hb,
    (S.Z1.mem_orthogonal _).mp hc _ h.val.property⟩
  · rwa [← LinearMap.orthogonal_ker]
  · rw [← hz]
    dsimp [c]
    abel
  · rw [← LinearMap.adjoint_inner_right, hh, inner_zero_right]

section Map

variable {X' Y' Z' : Type*} [NormedAddCommGroup X'] [InnerProductSpace 𝕜 X'] [FiniteDimensional 𝕜 X']
  [NormedAddCommGroup Y'] [InnerProductSpace 𝕜 Y'] [FiniteDimensional 𝕜 Y']
  [NormedAddCommGroup Z'] [InnerProductSpace 𝕜 Z']
  {T : OverlapComplex 𝕜 X' Y' Z'}

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z]
  in
/-- Chain maps act on harmonic representatives through the original quotient map. -/
def Hom.harmonicMap (f : Hom S T) : S.Harmonic →ₗ[𝕜] T.Harmonic :=
  T.harmonicEquiv.toLinearMap.comp (f.h1.comp S.harmonicEquiv.symm.toLinearMap)

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] [FiniteDimensional 𝕜 Y'] in
theorem Hom.harmonicMap_apply (f : Hom S T) (h : S.Harmonic) :
    f.harmonicMap S h = T.Harmonic.orthogonalProjectionOnto (f.cocycles h.val) := by
  change T.harmonicEquiv (f.h1 (S.harmonicEquiv.symm h)) = _
  rw [S.harmonicEquiv_symm, Hom.h1_mk, T.harmonicEquiv_mk]

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] [FiniteDimensional 𝕜 Y'] in
theorem Hom.harmonicMap_bound (f : Hom S T) (b : ℝ)
    (hb : ∀ y, ‖f.f₁ y‖ ≤ b * ‖y‖) (h : S.Harmonic) :
    ‖f.harmonicMap S h‖ ≤ b * ‖h‖ := by
  rw [Hom.harmonicMap_apply]
  exact (T.Harmonic.norm_orthogonalProjectionOnto_apply_le _).trans (hb h.val.val)

variable {X'' Y'' Z'' : Type*}
  [NormedAddCommGroup X''] [InnerProductSpace 𝕜 X''] [FiniteDimensional 𝕜 X'']
  [NormedAddCommGroup Y''] [InnerProductSpace 𝕜 Y'']
  [NormedAddCommGroup Z''] [InnerProductSpace 𝕜 Z'']
  {U : OverlapComplex 𝕜 X'' Y'' Z''}

omit [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Z] [FiniteDimensional 𝕜 Y'] in
theorem Hom.harmonicMap_comp (f : Hom S T) (g : Hom T U) :
    (g.comp f).harmonicMap S = (g.harmonicMap T).comp (f.harmonicMap S) := by
  apply LinearMap.ext
  intro h
  change U.harmonicEquiv ((g.comp f).h1 (S.harmonicEquiv.symm h)) =
    U.harmonicEquiv (g.h1 (T.harmonicEquiv.symm (T.harmonicEquiv
      (f.h1 (S.harmonicEquiv.symm h)))))
  rw [Hom.h1_comp, LinearMap.comp_apply, LinearEquiv.symm_apply_apply]


end Map

end

end Incidence.Linearized.OverlapComplex
