module

public import CRT.Algebraic.Observation.QuietTransfer

/-!
# The entire band below a response cutoff

Take the orthogonal complement of all strictly higher modes, keeping
ties. `retained` compares its dimension with any injected low-response
plane. The mode test in `bandBound` also controls mixtures inside it.
-/

@[expose] public section
noncomputable section
namespace Incidence.Quiet
open Module LinearMap
open scoped InnerProductSpace
variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U] {τ : ℝ}

/-- Right Gram modes indexed with multiplicity. -/
abbrev modes (F : E →ₗ[ℂ] E) :=
  F.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

/-- Squared gain in the chosen eigenbasis. -/
abbrev level (F : E →ₗ[ℂ] E) :=
  F.isSymmetric_adjoint_comp_self.eigenvalues rfl

/-- Closed spectral cutoff in squared units. -/
def band (F : E →ₗ[ℂ] E) (t : ℝ) : Submodule ℂ E :=
  ⨅ i, ⨅ (_ : t < level F i), LinearMap.ker (innerₛₗ ℂ (modes F i))

variable {F : E →ₗ[ℂ] E} {t : ℝ} {i : Fin (finrank ℂ E)}

/-- A tied direction belongs to the retained band. -/
theorem inside (h : level F i ≤ t) : modes F i ∈ band F t := by
  simp only [band,Submodule.mem_iInf,LinearMap.mem_ker,innerₛₗ_apply_apply]
  intro j g
  exact (modes F).orthonormal.2 (show j ≠ i by rintro rfl; exact (not_lt.mpr h) g)

/-- Higher modes are orthogonal to the whole band. -/
theorem outside (h : t < level F i) : modes F i ∈ (band F t)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v e
  simp only [band,Submodule.mem_iInf,LinearMap.mem_ker,innerₛₗ_apply_apply] at e
  exact inner_eq_zero_symm.mp (e i h)

private theorem offset (F : E →ₗ[ℂ] E) (t : ℝ) (x : E) :
    ‖F x‖^2 - t*‖x‖^2 = ∑ i, (level F i - t)*‖⟪x,modes F i⟫_ℂ‖^2 := by
  have h : (‖F x‖^2 : ℝ) = ∑ i, level F i * ‖⟪x,modes F i⟫_ℂ‖^2 := by
    apply Complex.ofReal_injective
    have hs : (‖F x‖ : ℂ)^2 = ⟪F x,F x⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F x)).symm
    rw [Complex.ofReal_sum,Complex.ofReal_pow,hs,
      ← adjoint_inner_left,← (modes F).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro j _
    have e : F.adjoint (F (modes F j)) = (level F j : ℂ) • modes F j :=
      F.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl j
    rw [adjoint_inner_left,← adjoint_inner_right,e,inner_smul_right,
      Complex.ofReal_mul,Complex.ofReal_pow,← inner_conj_symm (modes F j) x,
      mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp_rw [h,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    (modes F).sum_sq_norm_inner_left]

/-- Every combination inside the closed band meets the cutoff. -/
theorem bandBound {x : E} (e : x ∈ band F t) : ‖F x‖^2 ≤ t*‖x‖^2 := by
  rw [← sub_nonpos,offset]
  apply Finset.sum_nonpos
  intro j _
  rcases le_or_gt (level F j) t with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
  rw [((band F t).mem_orthogonal _).mp (outside h) x e]
  simp

/-- A response plane cannot have more dimensions than the spectral band.
Project onto the band and test injectivity on the high complement. -/
theorem retained {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (X : V →ₗ[ℂ] E) (inj : Function.Injective X)
    (small : ∀ v, ‖F (X v)‖^2 ≤ t * ‖X v‖^2) :
    finrank ℂ V ≤ finrank ℂ (band F t) := by
  apply finrank_le_finrank_of_injective (f :=
    (band F t).orthogonalProjectionOnto.toLinearMap.comp X)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v z
  change (band F t).orthogonalProjectionOnto (X v) = 0 at z
  have g : X v ∈ (band F t)ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp z
  let a (i : Fin (finrank ℂ E)) := ‖⟪X v,modes F i⟫_ℂ‖^2
  have zero (i) (h : level F i ≤ t) : a i = 0 := by
    unfold a
    rw [inner_eq_zero_symm.mp (((band F t).mem_orthogonal _).mp g _ (inside h))]
    simp
  have nn (i) : 0 ≤ (level F i-t)*a i := by
    rcases le_or_gt (level F i) t with h|h
    · rw [zero i h,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)
  have e := sub_nonpos.mpr (small v)
  rw [offset] at e
  have all (i) : a i = 0 := by
    rcases le_or_gt (level F i) t with h|h
    · exact zero i h
    have p := (Finset.single_le_sum (f := fun j => (level F j-t)*a j)
      (fun j _ => nn j) (Finset.mem_univ i)).trans e
    exact (mul_eq_zero.mp (le_antisymm p (nn i))).resolve_left (sub_pos.mpr h).ne'
  have u := (modes F).sum_sq_norm_inner_left (X v)
  change ∑ i, a i = _ at u
  simp only [all,Finset.sum_const_zero,eq_comm (a := (0 : ℝ)),sq_eq_zero_iff,norm_eq_zero] at u
  exact inj (u.trans (map_zero X).symm)

end Incidence.Quiet
