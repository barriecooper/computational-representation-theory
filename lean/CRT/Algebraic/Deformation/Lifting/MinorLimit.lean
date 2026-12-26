module

public import CRT.Algebraic.Deformation.Lifting.MinorEvaluation
import CRT.Algebraic.Deformation.Lifting.WordCoordinates

/-!
# A graded obstruction stable under arbitrary slice perturbation

Freeze independent columns at the target and project by a fixed linear
decoder. After expansion every decoded entry is polynomial in the slices,
even though no topology on the whole function space is needed.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Graded
open Matrix Module Submodule Filter Topology
open scoped Pointwise
variable {t n k d : ℕ} {T : Fin t → Sq n}

private theorem triple (R : Forms t →ₗ[ℂ] (Fin d → ℂ)) (f : Forms t)
    (i j a b c e : Fin n) :
    Continuous fun Y : Fin t → Sq n =>
      R (entry Y i j * entry Y a b * entry Y c e * f) := by
  simp only [entry,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul]
  fun_prop

private theorem decoded (R : Forms t →ₗ[ℂ] (Fin d → ℂ)) (f : Forms t) (p : Pick n) :
    Continuous fun Y : Fin t → Sq n => R (minor Y p * f) := by
  simp only [minor,det_fin_three,of_apply,sub_mul,add_mul,map_sub,map_add]
  repeat' first | apply Continuous.sub | apply Continuous.add | apply triple

private theorem persist {v : Fin d → Forms t} (hi : LinearIndependent ℂ v)
    (p : Fin d → Pick n) (f : Fin d → Forms t)
    (e : ∀ i, minor T (p i) * f i = v i) :
    ∀ᶠ Y in 𝓝 T, LinearIndependent ℂ (fun i => minor Y (p i) * f i) := by
  obtain ⟨R,hR⟩ := (Fintype.linearCombination ℂ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  let F (Y : Fin t → Sq n) := fun i => R (minor Y (p i) * f i)
  have h : LinearIndependent ℂ (F T) := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination]
    have a : Fintype.linearCombination ℂ (F T) = LinearMap.id := by
      rw [← hR]
      apply LinearMap.ext
      intro x
      simp [F,Fintype.linearCombination_apply,e,map_sum]
    rw [a]
    exact Function.injective_id
  have hc : Continuous F := continuous_pi fun i => decoded R (f i) (p i)
  filter_upwards [hc.continuousAt.eventually h.eventually] with Y hy
  exact LinearIndependent.of_comp R hy

/-- The Hilbert value can jump up at a limit. -/
theorem nearby (T : Fin t → Sq n) (k : ℕ) : ∀ᶠ Y in 𝓝 T, H Y k ≤ H T k := by
  let S := Set.range (minor T) * (↑(L t ^ k) : Set (Forms t))
  have he : span ℂ S = relations T k := by
    unfold S
    rw [← span_mul_span,span_eq]
    rfl
  let : FiniteDimensional ℂ (span ℂ S) := he.symm ▸ finite_relations T k
  obtain ⟨v,hv,_,hi⟩ := exists_fun_fin_finrank_span_eq ℂ S
  have ex (i : Fin (finrank ℂ (span ℂ S))) :
      ∃ p f, f ∈ L t ^ k ∧ minor T p * f = v i := by
    obtain ⟨_,⟨p,rfl⟩,f,hf,e⟩ := hv i
    exact ⟨p,f,hf,e⟩
  choose p f hf e using ex
  filter_upwards [persist hi p f e] with Y hy
  have le : span ℂ (Set.range fun i => minor Y (p i) * f i) ≤ relations Y k := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mul_mem_mul (subset_span (Set.mem_range_self _)) (hf i)
  have r := finrank_mono le
  rw [finrank_span_eq_card hy,Fintype.card_fin,he] at r
  exact Nat.sub_le_sub_left r _

/-- At mixed border budget equal to the number of independent slices,
every homogeneous degree at least three retains at least t dimensions. -/
theorem border (hi : LinearIndependent ℂ T)
    (h : T ∈ closure (Set.range (@tensorOfOutput n n t t))) (k : ℕ) : t ≤ H T k := by
  obtain ⟨r,hr⟩ := coordinate_minor T hi
  have ho := (continuous_columns (entries r)).matrix_det.continuousAt.eventually_ne
    (isUnit_iff_ne_zero.mp hr)
  obtain ⟨Y,⟨hy,hu⟩,hY⟩ := (((mem_closure_iff_frequently.mp h).and_eventually ho).and_eventually
    (nearby T k)).exists
  exact (actual (decoder_independent _ _ (isUnit_iff_ne_zero.mpr hu)) hy k).trans hY

end Incidence.BilinearTensor.Graded
