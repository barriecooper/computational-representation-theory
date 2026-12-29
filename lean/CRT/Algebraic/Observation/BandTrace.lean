module

public import CRT.Algebraic.Observation.QuietBand

/-!
# A balanced trace rules out a strictly cheap spectral half

If the low band fills the output dimension of a cheap reading P and
P expands every one of its vectors, P strictly contracts the orthogonal
complement. `traceBarrier` uses this to test a whole spectral band.
-/

@[expose] public section
noncomputable section
namespace Incidence.Quiet
open Module LinearMap
open scoped InnerProductSpace
variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U] {τ : ℝ}

private theorem opposite {P : E →ₗ[ℂ] U} {L : Submodule ℂ E}
    (large : finrank ℂ U ≤ finrank ℂ L)
    (bound : ∀ x, ‖P x‖^2 ≤ 2*‖x‖^2)
    (cheap : ∀ x ∈ L, x ≠ 0 → ‖x‖^2 < ‖P x‖^2)
    {v : E} (outside : v ∈ Lᗮ) (nv : v ≠ 0) : ‖P v‖^2 < ‖v‖^2 := by
  let T := P.domRestrict L
  have i : Function.Injective T := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro z e
    by_contra a
    have h := cheap z z.property (fun p => a (Subtype.ext p))
    change P z = 0 at e
    rw [e,norm_zero] at h
    nlinarith [sq_nonneg ‖(z:E)‖]
  have onto := (injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (finrank_le_finrank_of_injective i) large)).mp i
  obtain ⟨w,h⟩ := onto (P v)
  change P w = P v at h
  by_contra! r
  have m : (w:E) ≠ 0 := by
    intro e
    rw [e,map_zero] at h
    rw [← h,norm_zero] at r
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr nv)]
  have a := cheap w w.property m
  rw [h] at a
  have b := bound (w+v)
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((L.mem_orthogonal _).mp outside w w.property)
  rw [map_add,h,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at b
  nlinarith

private theorem readTrace (Q : E →ₗ[ℂ] E) (F : E →ₗ[ℂ] E) (t : ℝ) :
    (trace ℂ E (Q.comp (F.adjoint.comp F - (t:ℂ) • LinearMap.id))).re =
      ∑ i, (level F i - t) * (⟪modes F i,Q (modes F i)⟫_ℂ).re := by
  let b := modes F
  let W := Q.comp (F.adjoint.comp F - (t:ℂ) • LinearMap.id)
  have tr : trace ℂ E W = ∑ i, ⟪b i,W (b i)⟫_ℂ := by
    rw [trace_eq_matrix_trace ℂ b.toBasis]
    apply Fintype.sum_congr
    intro i
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis,b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
  rw [tr,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : F.adjoint (F (b i)) = (level F i : ℂ) • b i :=
    F.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  unfold W
  rw [comp_apply,LinearMap.sub_apply,comp_apply,e,LinearMap.smul_apply,LinearMap.id_apply,← sub_smul,
    map_smul,inner_smul_right,← Complex.ofReal_sub,Complex.re_ofReal_mul]

/-- A vanishing centered trace excludes a strict gain advantage on a
band of at least the readout dimension. No simple spectrum required. -/
theorem traceBarrier (F Q : E →ₗ[ℂ] E) (P : E →ₗ[ℂ] U) (t : ℝ)
    (wide : finrank ℂ U < finrank ℂ E)
    (bound : ∀ x, ‖P x‖^2 ≤ 2*‖x‖^2)
    (price : ∀ x, (⟪x,Q x⟫_ℂ).re = ‖P x‖^2 - ‖x‖^2)
    (bal : trace ℂ E (Q.comp (F.adjoint.comp F - (t:ℂ) • LinearMap.id)) = 0)
    (large : finrank ℂ U ≤ finrank ℂ (band F t)) :
    ¬ ∀ x ∈ band F t, x ≠ 0 → ‖x‖^2 < ‖P x‖^2 := by
  intro cheap
  have r := readTrace Q F t
  rw [bal,Complex.zero_re] at r
  have no (i) := (modes F).orthonormal.ne_zero i
  have high : ∃ i, t < level F i := by
    by_contra! all
    have univ : band F t = ⊤ := by
      ext v
      simp only [band,Submodule.mem_iInf,Submodule.mem_top,iff_true]
      exact fun i a => False.elim (not_lt.mpr (all i) a)
    rw [univ] at cheap
    have inj : Function.Injective P := by
      rw [← ker_eq_bot,ker_eq_bot']
      intro x z
      by_contra h
      have u := cheap x trivial h
      rw [z,norm_zero] at u
      nlinarith [sq_nonneg ‖x‖]
    exact wide.not_ge (finrank_le_finrank_of_injective inj)
  obtain ⟨j,h⟩ := high
  apply (ne_of_gt (Finset.sum_neg' _ ⟨j,Finset.mem_univ _,?_⟩)) r
  · intro i _
    rw [price]
    rcases le_or_gt (level F i) t with z|z
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z)
        (sub_nonneg.mpr (cheap _ (inside z) (no i)).le)
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr z)
      (sub_neg.mpr (opposite large bound cheap (outside z) (no i)))).le
  · rw [price]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h)
      (sub_neg.mpr (opposite large bound cheap (outside h) (no j)))

end Incidence.Quiet
