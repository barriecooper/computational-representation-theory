module

public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction
public import CRT.Algebraic.Deformation.Lifting.SchurEnergy

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {P V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Least-squares extension of the forcing. On compatible parameters it
is the minimum-norm internal lift. -/
def singularExtension (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) : P →ₗ[ℝ] V :=
  C.kerᗮ.subtype.comp ((reconstructLinear C).comp (-LinearMap.adjoint B))

def singularEffective (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) : P →ₗ[ℝ] P :=
  A + B.comp (singularExtension B C)

theorem extension_compatible (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) (p : P)
    (hp : -LinearMap.adjoint B p ∈ C.range) :
    C (singularExtension B C p) = -LinearMap.adjoint B p := by
  change C (reconstruct C (-LinearMap.adjoint B p)).val = _
  rw [reconstruct_image, Submodule.starProjection_eq_self_iff.mpr hp]

theorem nonnegative_forcing_compatible (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (hC : C.IsSymmetric) (h : ∀ p v, 0 ≤ energy A B C p v) (p : P) :
    -LinearMap.adjoint B p ∈ C.range := by
  rw [← hC.adjoint_eq, ← LinearMap.orthogonal_ker]
  apply (C.ker.mem_orthogonal _).mpr
  intro v hv
  rw [inner_neg_right, LinearMap.adjoint_inner_right,
    nonnegative_kills_internal_kernel A B C h v hv, inner_zero_left, neg_zero]

theorem singular_lift_fibre (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) (p : P)
    (hp : -LinearMap.adjoint B p ∈ C.range) (v : V) :
    C v = -LinearMap.adjoint B p ↔ v - singularExtension B C p ∈ C.ker := by
  rw [LinearMap.mem_ker, map_sub, extension_compatible B C p hp, sub_eq_zero]

theorem singular_extension_minimum_norm (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) (p : P)
    (hp : -LinearMap.adjoint B p ∈ C.range) (v : V) (hv : C v = -LinearMap.adjoint B p) :
    ‖v‖^2 = ‖singularExtension B C p‖^2 + ‖v-singularExtension B C p‖^2 :=
  reconstruction_minimum_norm C _ v (hv.trans (extension_compatible B C p hp).symm)

theorem singular_attains_iff (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (hC : C.IsSymmetric) (h : ∀ p v, 0 ≤ energy A B C p v) (p f : P) :
    (system A B C).Attains p f ↔ f = singularEffective A B C p := by
  have hc := extension_compatible B C p (nonnegative_forcing_compatible A B C hC h p)
  have hf : (system A B C).Attains p (singularEffective A B C p) :=
    ⟨⟨singularExtension B C p,hc⟩, add_comm _ _⟩
  exact ⟨fun hf' => singular_output_unique A B C
    (nonnegative_kills_internal_kernel A B C h) p f _ hf' hf, fun he => he ▸ hf⟩

theorem singular_effective_nonnegative (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (hC : C.IsSymmetric) (h : ∀ p v, 0 ≤ energy A B C p v) (p : P) :
    0 ≤ ⟪p,singularEffective A B C p⟫ := by
  have he := h p (singularExtension B C p)
  unfold energy at he
  rw [extension_compatible B C p (nonnegative_forcing_compatible A B C hC h p),
    add_neg_cancel, inner_zero_right, add_zero] at he
  exact he

theorem singular_effective_symmetric (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (hA : A.IsSymmetric) (hC : C.IsSymmetric) (h : ∀ p v, 0 ≤ energy A B C p v) :
    (singularEffective A B C).IsSymmetric := by
  intro p q
  let u := singularExtension B C p
  let v := singularExtension B C q
  have hu : C u = -LinearMap.adjoint B p :=
    extension_compatible B C p (nonnegative_forcing_compatible A B C hC h p)
  have hv : C v = -LinearMap.adjoint B q :=
    extension_compatible B C q (nonnegative_forcing_compatible A B C hC h q)
  change ⟪A p+B u,q⟫ = ⟪p,A q+B v⟫
  rw [inner_add_left, inner_add_right, hA p q, ← LinearMap.adjoint_inner_right B u q,
    ← LinearMap.adjoint_inner_left B v p]
  have he := hC u v
  rw [hu, hv, inner_neg_left, inner_neg_right] at he
  linarith

end

end Incidence.Linearized.Schur
