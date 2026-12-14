module

public import CRT.Algebraic.Deformation.Batch
public import CRT.Algebraic.Deformation.Lifting.OverlapHodge

/-! A metric on slot directions and one on observed values are choices.
Use explicit coordinates so that changing the presentation does not silently
transport either metric. The adjoint is Hermitian over the complex field. -/

@[expose] public section
namespace Incidence.ProductWitnessTangent
open Module LinearMap Linearized
open scoped InnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A minimum-norm least-squares solution, with exact excess energies
for arbitrary residuals and for alternative lifts of the same fitted output. -/
theorem least_energy (A : E →ₗ[ℂ] F) (y : F) :
    ∃ x : E, x ∈ A.kerᗮ ∧ A x = A.range.starProjection y ∧
      y - A x ∈ (A.comp A.adjoint).ker ∧
      (∀ z, ‖y - A z‖^2 = ‖A x - A z‖^2 + ‖y - A x‖^2) ∧
      (∀ z, A z = A x → ‖z‖^2 = ‖z-x‖^2 + ‖x‖^2) ∧
      ∀ σ : ℝ, (∀ u ∈ A.kerᗮ, σ * ‖u‖ ≤ ‖A u‖) → σ * ‖x‖ ≤ ‖y‖ := by
  obtain ⟨u,hu⟩ := A.range.starProjection_apply_mem y
  let x := u - A.ker.starProjection u
  have hx : x ∈ A.kerᗮ := A.ker.sub_starProjection_mem_orthogonal u
  have he : A x = A.range.starProjection y := by
    unfold x
    rw [map_sub,mem_ker.mp (A.ker.starProjection_apply_mem u),sub_zero,hu]
  have hr : y - A x ∈ A.rangeᗮ := by rw [he]; exact A.range.sub_starProjection_mem_orthogonal y
  refine ⟨x,hx,he,by rw [ker_self_comp_adjoint,← orthogonal_range]; exact hr,?_,?_,?_⟩
  · intro z
    have h := (Submodule.mem_orthogonal _ _).mp hr (A x - A z)
      (A.range.sub_mem (mem_range_self _ _) (mem_range_self _ _))
    simp only [pow_two]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,
      show A x - A z + (y - A x) = y - A z by abel]
  · intro z hz
    have h := (Submodule.mem_orthogonal _ _).mp hx (z-x)
      (mem_ker.mpr (by rw [map_sub,hz,sub_self]))
    simp only [pow_two]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,sub_add_cancel]
  · intro σ h
    exact (h x hx).trans (by rw [he]; exact A.range.norm_starProjection_apply_le y)

/-- With zero outgoing differential the existing Hodge operator is the
empirical Gram operator. No triple compatibility equation is imposed. -/
def variationComplex (A : E →ₗ[ℂ] F) : OverlapComplex ℂ E F F :=
  ⟨A,0,by simp⟩

theorem gram_hodge (A : E →ₗ[ℂ] F) :
    (variationComplex A).hodgeLaplacian = A.comp A.adjoint := by
  simp [OverlapComplex.hodgeLaplacian,variationComplex]

omit [FiniteDimensional ℂ F] in
/-- A fixed finite dimensional embedding has a positive lower gain.
Neither this constant nor an upper gain is uniform in the batch. -/
theorem embedding_gain (A : E →ₗ[ℂ] F) (ha : Function.Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖ ≤ ‖A u‖ := by
  let L := (LinearEquiv.ofInjective A ha).symm.toLinearMap.toContinuousLinearMap
  refine ⟨(‖L‖+1)⁻¹,by positivity,fun u => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < ‖L‖ + 1)]
  have h := L.le_opNorm (A.rangeRestrict u)
  have he : L (A.rangeRestrict u) = u := (LinearEquiv.ofInjective A ha).symm_apply_apply u
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

omit [FiniteDimensional ℂ F] in
theorem normal_gain (A : E →ₗ[ℂ] F) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ u ∈ A.kerᗮ, σ * ‖u‖ ≤ ‖A u‖ := by
  let B := A.domRestrict A.kerᗮ
  have hi : Function.Injective B := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp
      ((Submodule.mem_orthogonal _ _).mp u.property u.val (mem_ker.mpr hu)))
  obtain ⟨c,hc,h⟩ := embedding_gain B hi
  exact ⟨c,hc,fun u hu => h ⟨u,hu⟩⟩

variable {n r t : ℕ} {ι : Type}
open ProjectiveProductPrograms

/-- Parameter coordinates go into actual directions, observation coordinates
come out of actual batches. Both maps are linear equivalences. -/
def metricJ (p : TupleProgram r t ι) (Z : Fin n → Fin r → ℂ)
    (P : E ≃ₗ[ℂ] Direction r t ι) (O : (Fin n → ι → ℂ) ≃ₗ[ℂ] F) : E →ₗ[ℂ] F :=
  O.toLinearMap.comp ((batchJ p Z).comp P.toLinearMap)

/-- For a separating batch, membership in the tangent kernel operator's
image decides the original marked obstruction for a polynomial target. -/
theorem gram_lift (p : TupleProgram r t ι) {Z : Fin n → Fin r → ℂ}
    (hz : Function.Injective (sample (2^t) ι Z))
    (P : E ≃ₗ[ℂ] Direction r t ι) (O : (Fin n → ι → ℂ) ≃ₗ[ℂ] F)
    (v : boundedOutputs r (2^t) ι) :
    let A := metricJ p Z P O
    O (sample (2^t) ι Z v) ∈ (A.comp A.adjoint).range ↔ obstruction p v = 0 := by
  intro A
  rw [range_self_comp_adjoint,← sample_lift_iff p hz v]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨P x,O.injective hx⟩
  · rintro ⟨d,hd⟩
    refine ⟨P.symm d,?_⟩
    change O (batchJ p Z (P (P.symm d))) = _
    rw [P.apply_symm_apply,hd]

end
end Incidence.ProductWitnessTangent
