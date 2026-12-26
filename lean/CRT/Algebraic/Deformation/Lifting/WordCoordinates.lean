module

public import CRT.Algebraic.Deformation.Lifting.JointIdempotents

/-!
# Stable coordinates from words in the slices

Choose a nonsingular coordinate minor before taking a limit.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

/-- Choosing the original output coordinates generates all directions. -/
theorem joint_directions (T : Tensor n n k) (b : Fin k → ℂ) :
    joint (chart b T) = Algebra.adjoin ℂ (Set.range fun w =>
      (mixedContraction T b)⁻¹ * mixedContraction T w) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨Pi.single i 1,?_⟩
    have he : mixedContraction T (Pi.single i 1) = slice T i := by
      ext x y
      simp [mixedContraction,slice,Pi.single_apply,ite_mul]
    dsimp only
    rw [he]; rfl
  · apply Algebra.adjoin_le
    rintro _ ⟨w,rfl⟩
    have he : mixedContraction T w = ∑ i, w i • slice T i := by
      ext x y
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]; rfl
    dsimp only
    rw [he,Matrix.mul_sum]
    apply Submodule.sum_mem (joint (chart b T)).toSubmodule
    intro i _
    rw [Matrix.mul_smul]
    exact (joint (chart b T)).toSubmodule.smul_mem _
      (show chart b T i ∈ joint (chart b T) from Algebra.subset_adjoin ⟨i,rfl⟩)

def words (w : Fin d → List (Fin k)) (X : Fin k → Sq n) (i : Fin d) := ((w i).map X).prod

theorem continuous_words (w : Fin d → List (Fin k)) :
    Continuous (words (n := n) w) := by
  have aux (l : List (Fin k)) : Continuous (fun X : Fin k → Sq n => (l.map X).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (continuous_apply i).matrix_mul ih
  exact continuous_pi fun i => aux (w i)

theorem word_basis (X : Fin k → Sq n) (h : finrank ℂ (joint X) = d) :
    ∃ w : Fin d → List (Fin k), LinearIndependent ℂ (words w X) ∧
      Submodule.span ℂ (Set.range (words w X)) = (joint X).toSubmodule := by
  let f (l : List (Fin k)) := (l.map X).prod
  obtain ⟨ι,g,_,hs,hi⟩ := exists_linearIndependent' ℂ f
  have : Finite ι := hi.finite
  let := Fintype.ofFinite ι
  have he : Submodule.span ℂ (Set.range (f ∘ g)) = (joint X).toSubmodule :=
    hs.trans (joint_words X).symm
  have hc : Fintype.card ι = d := by rw [← finrank_span_eq_card hi,he]; exact h
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨g ∘ e,hi.comp e e.injective,?_⟩
  change Submodule.span ℂ (Set.range ((f ∘ g) ∘ e)) = _
  rw [e.surjective.range_comp,he]

/-- Read a fixed list of row and column positions. -/
def entries (r : Fin d → Fin n × Fin n) : Sq n →ₗ[ℂ] (Fin d → ℂ) where
  toFun A i := A (r i).1 (r i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An independent matrix list admits a square nonsingular coordinate minor. -/
theorem coordinate_minor (v : Fin d → Sq n) (h : LinearIndependent ℂ v) :
    ∃ r : Fin d → Fin n × Fin n, IsUnit (columns (entries r) v).det := by
  let M : Matrix (Fin n × Fin n) (Fin d) ℂ := Matrix.of fun p i => v i p.1 p.2
  have hi : LinearIndependent ℂ M.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp h c
    ext i j
    simpa [M,Matrix.col,Matrix.sum_apply,Finset.sum_apply] using congrFun hc (i,j)
  have hd : finrank ℂ (Submodule.span ℂ (Set.range M.row)) = d := by
    rw [← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card hi,Fintype.card_fin]
  obtain ⟨b,hb,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range M.row)
  let e := finCongr hd.symm
  choose r hr using fun i => hb (e i)
  have he : (columns (entries r) v).row = b ∘ e := funext hr
  refine ⟨r,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr ?_))⟩
  apply LinearIndependent.rank_matrix
  rw [he]
  exact hl.comp e e.injective

theorem word_minor {X : Fin k → Sq n} (w : Fin d → List (Fin k))
    (h : LinearIndependent ℂ (words w X)) :
    ∃ r : Fin d → Fin n × Fin n, ∀ᶠ Y in 𝓝 X,
      IsUnit (columns (entries r) (words w Y)).det ∧ LinearIndependent ℂ (words w Y) := by
  obtain ⟨r,hr⟩ := coordinate_minor _ h
  refine ⟨r,?_⟩
  have hc := ((continuous_columns (entries r)).comp (continuous_words w)).matrix_det
  filter_upwards [hc.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hr)] with Y hy
  exact ⟨isUnit_iff_ne_zero.mpr hy,decoder_independent _ _ (isUnit_iff_ne_zero.mpr hy)⟩

def actionMatrix (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → Sq n) (a : Sq n) :=
  (columns R v)⁻¹ * columns R (fun j => a * v j)

theorem actionMatrix_continuous (R : Sq n →ₗ[ℂ] (Fin d → ℂ))
    (v : Fin d → Sq n) (a : Sq n) (hu : IsUnit (columns R v).det) :
    ContinuousAt (fun p : (Fin d → Sq n) × Sq n => actionMatrix R p.1 p.2) (v,a) := by
  have hi := continuousAt_matrix_inv (columns R v) (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hu))
  have hc : Continuous (fun p : (Fin d → Sq n) × Sq n => columns R (fun j => p.2 * p.1 j)) :=
    (continuous_columns R).comp (continuous_pi fun j =>
      continuous_snd.matrix_mul ((continuous_apply j).comp continuous_fst))
  exact (hi.comp (f := fun p : (Fin d → Sq n) × Sq n => columns R p.1)
    ((continuous_columns R).comp continuous_fst).continuousAt).mul hc.continuousAt

theorem actionMatrix_column (R : Sq n →ₗ[ℂ] (Fin d → ℂ))
    (v : Fin d → Sq n) (a : Sq n) (hu : IsUnit (columns R v).det)
    (j : Fin d) (hm : a * v j ∈ Submodule.span ℂ (Set.range v)) :
    ∑ i, actionMatrix R v a i j • v i = a * v j := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have he : R (a * v j) = columns R v *ᵥ c := by
    rw [← hc,map_sum]
    funext i
    simp [columns,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  have hh : (columns R v)⁻¹ *ᵥ R (a * v j) = c := by
    rw [he,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]
  have h (i) : actionMatrix R v a i j = c i := congrFun hh i
  simp only [h,hc]


theorem words_mem (w : Fin d → List (Fin k)) (X : Fin k → Sq n) (i : Fin d) :
    words w X i ∈ joint X := by
  change words w X i ∈ (joint X).toSubmodule
  rw [joint_words]
  exact Submodule.subset_span ⟨w i,rfl⟩

theorem paired_words_span {Y : Fin k → Sq (t+t)} (p : PairedChart Y t)
    (w : Fin t → List (Fin k)) (hi : LinearIndependent ℂ (words w Y)) :
    Submodule.span ℂ (Set.range (words w Y)) = (joint Y).toSubmodule ∧
    (joint Y).toSubmodule = LinearMap.range (model p.U p.V) := by
  have h₁ : Submodule.span ℂ (Set.range (words w Y)) ≤ (joint Y).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact words_mem _ _ _
  have h₂ : (joint Y).toSubmodule ≤ LinearMap.range (model p.U p.V) :=
    fun x hx => p.covers x hx
  have he := Submodule.eq_of_le_of_finrank_le (h₁.trans h₂) (by
    rw [finrank_span_eq_card hi,Fintype.card_fin]
    simpa using LinearMap.finrank_range_le (model p.U p.V))
  exact ⟨le_antisymm h₁ (h₂.trans he.ge),le_antisymm h₂ (he.ge.trans h₁)⟩

/-- One list of words and one coordinate minor recover all multiplication
tables at the limit and on the nearby paired locus. -/
theorem stable_word_action (X : Fin k → Sq (t+t)) (hd : finrank ℂ (joint X) = t) :
    ∃ (w : Fin t → List (Fin k)) (r : Fin t → Fin (t+t) × Fin (t+t)),
      ∀ᶠ Y in 𝓝 X, IsUnit (columns (entries r) (words w Y)).det ∧
      (Y = X ∨ Nonempty (PairedChart Y t) →
        Submodule.span ℂ (Set.range (words w Y)) = (joint Y).toSubmodule ∧
        ∀ a ∈ joint Y, ∀ j,
          (∑ i, actionMatrix (entries r) (words w Y) a i j • words w Y i) = a * words w Y j) := by
  obtain ⟨w,hi,hs⟩ := word_basis X hd
  obtain ⟨r,hr⟩ := word_minor w hi
  refine ⟨w,r,?_⟩
  filter_upwards [hr] with Y h
  refine ⟨h.1,fun hy => ?_⟩
  have he : Submodule.span ℂ (Set.range (words w Y)) = (joint Y).toSubmodule := by
    rcases hy with rfl | hp
    · exact hs
    · exact (paired_words_span (Classical.choice hp) w h.2).1
  refine ⟨he,fun a ha j => actionMatrix_column _ _ _ h.1 j ?_⟩
  rw [he]
  exact (joint Y).mul_mem ha (words_mem w Y j)

end
end Incidence.BilinearTensor
