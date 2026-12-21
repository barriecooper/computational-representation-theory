module

public import CRT.Homological.Quivers.Results.Diamond.ImageSpecialization
public import CRT.Homological.Quivers.Results.Diamond.ImageAlgebra
public import CRT.Algebraic.Geometry.Results.StableLaurent
public import CRT.Complexity.Escape
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Losing one matrix coordinate

The orthogonal projection tests what the image retains. The price of an exact lift tests how
much input is needed to produce a fixed observation. These tests differ even when the image
stays constant throughout the punctured parameter domain.
-/

@[expose] public section

namespace Incidence.DiamondRepresentation

open Filter

noncomputable section

abbrev MatrixMetric := EuclideanSpace ℂ (Fin 4 × Fin 4)

def matrixCoordinates : MatrixFour ℂ ≃ₗ[ℂ] MatrixMetric where
  toFun m := WithLp.toLp 2 (fun ij => m ij.1 ij.2)
  invFun x := Matrix.of (fun i j => x (i,j))
  left_inv _ := rfl
  right_inv x := by ext ij; cases ij; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- View the image algebra as a subspace of the marked Euclidean matrix coordinates. The
coordinate choice matters for both projection and norm. -/
def imageMetric (a : ℂ) : Submodule ℂ MatrixMetric :=
  (imageAlgebra a).toSubmodule.map matrixCoordinates.toLinearMap

/-- Slots intrinsic to the supplied path action, with the terminal arrow
present precisely at nonzero parameter. -/
def imageSlot (a : ℂ) (i j : Fin 4) : Prop :=
  i=j ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨
    (i=3 ∧ j=0) ∨ (i=3 ∧ j=1) ∨ (i=3 ∧ j=2 ∧ a≠0)

@[simp] theorem matrixCoordinates_apply (m : MatrixFour ℂ) (i j : Fin 4) :
    matrixCoordinates m (i,j) = m i j := rfl

theorem image_support (a : ℂ) (m : MatrixFour ℂ) :
    m ∈ imageAlgebra a ↔ ∀ i j, ¬ imageSlot a i j → m i j = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ i j h
    change action (weights a) u i j = 0
    fin_cases i <;> fin_cases j <;> simp_all [imageSlot,weights,action]
  · intro h
    refine ⟨(fun i => m i i, ![m 1 0,m 2 0,m 3 1,-m 3 2/a], ![m 3 0,0]),?_⟩
    apply Matrix.ext
    intro i j
    change action (weights a) _ i j = m i j
    fin_cases i <;> fin_cases j <;> simp [weights,action]
    all_goals first
      | exact (h _ _ (by simp [imageSlot])).symm
      | by_cases ha : a = 0
        · have hm := h 3 2 (by simp [imageSlot,ha])
          simp [ha,hm]
        · field_simp [ha]

theorem imageMetric_support (a : ℂ) (x : MatrixMetric) :
    x ∈ imageMetric a ↔ ∀ ij : Fin 4 × Fin 4, ¬ imageSlot a ij.1 ij.2 → x ij = 0 := by
  constructor
  · rintro ⟨m,hm,rfl⟩ ij h
    exact (image_support a m).mp hm ij.1 ij.2 h
  · intro h
    refine ⟨matrixCoordinates.symm x, (image_support a _).mpr (fun i j => h (i,j)),?_⟩
    exact LinearEquiv.apply_symm_apply _ _

def imageMask (a : ℂ) (x : MatrixMetric) : MatrixMetric := by
  classical exact WithLp.toLp 2 (fun ij => if imageSlot a ij.1 ij.2 then x ij else 0)

theorem imageMetric_projection (a : ℂ) (x : MatrixMetric) :
    (imageMetric a).starProjection x = imageMask a x := by
  classical
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (imageMetric_support a _).mpr
    intro ij h
    change (if imageSlot a ij.1 ij.2 then x ij else 0) = 0
    simp [h]
  · intro y hy
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro ij _
    change inner ℂ (x ij-(if imageSlot a ij.1 ij.2 then x ij else 0)) (y ij) = 0
    by_cases h : imageSlot a ij.1 ij.2
    · simp [h]
    · rw [(imageMetric_support a y).mp hy ij h,inner_zero_right]

/-- Every nonzero parameter keeps the same supported slots. Consequently the orthogonal
projections agree even as the inverse response becomes unbounded. -/
theorem generic_projection (a : ℂ) (ha : a ≠ 0) :
    (imageMetric a).starProjection = (imageMetric 1).starProjection := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  rw [imageMetric_projection,imageMetric_projection]
  ext ij
  change (if imageSlot a ij.1 ij.2 then x ij else 0) =
    (if imageSlot 1 ij.1 ij.2 then x ij else 0)
  simp [imageSlot,ha]

/-- The marked matrix unit from 2 to 3 survives orthogonal projection at one and projects to zero
at zero. Cancellation of the two long paths at one cannot explain this loss. -/
theorem exceptional_terminal_projection :
    (imageMetric 1).starProjection (matrixCoordinates terminalUnit) = matrixCoordinates terminalUnit ∧
    (imageMetric 0).starProjection (matrixCoordinates terminalUnit) = 0 := by
  constructor
  · apply Submodule.starProjection_eq_self_iff.mpr
    apply (imageMetric_support 1 _).mpr
    intro ij h
    rcases ij with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp_all [terminalUnit,Matrix.single,imageSlot]
  · rw [imageMetric_projection]
    ext ij
    rcases ij with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [imageMask,terminalUnit,Matrix.single,imageSlot]

/-- Every exact lift of the terminal unit must solve `−a · u = 1` in the last arrow coordinate.
Its magnitude is `1 / ‖a‖`, hence two at one half. This price concerns one fixed observation
in the chosen coordinates, with no runtime estimate. -/
theorem terminal_preimage_size (a : ℂ) (ha : a ≠ 0) (u : QuotientCoordinates ℂ)
    (h : (comparison a (familyLinear a u)).val = terminalUnit) :
    ‖u.2.1 3‖ = ‖a‖⁻¹ := by
  have he := congrFun (congrFun h 3) 2
  change -a * u.2.1 3 = 1 at he
  have hc : u.2.1 3 = (-a)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (neg_ne_zero.mpr ha)).mpr (by rwa [mul_comm])
  rw [hc,norm_inv,norm_neg]

def specializationProjection (n : ℕ) : MatrixMetric →L[ℂ] MatrixMetric :=
  (imageMetric ((StableRepresentation.parameter n : ℝ) : ℂ)).starProjection

theorem specializationProjection_constant (n : ℕ) :
    specializationProjection n = (imageMetric 1).starProjection := by
  apply generic_projection
  have h : StableRepresentation.parameter n ≠ 0 := by
    unfold StableRepresentation.parameter
    exact inv_ne_zero (by positivity)
  exact_mod_cast h

theorem specialization_projection_escape :
    CRT.Escape.locus specializationProjection id = {(imageMetric 1).starProjection} := by
  ext q
  rw [CRT.Escape.mem_locus_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨U,V,hU,_,hq,hv,hd⟩ := t2_separation hn
    obtain ⟨n,hn',_⟩ := h U hU hq 0
    rw [specializationProjection_constant] at hn'
    exact Set.disjoint_left.mp hd hn' hv
  · rintro rfl U _ hp k
    exact ⟨k+1,by rwa [specializationProjection_constant],Nat.lt_succ_self _⟩

/-- The image loses exactly one dimension at zero. The path sum vanishes at one without any rank
drop there. -/
theorem imageMetric_rank (a : ℂ) :
    Module.finrank ℂ (imageMetric a) = if a = 0 then 8 else 9 := by
  unfold imageMetric
  rw [← (Submodule.equivMapOfInjective matrixCoordinates.toLinearMap
    matrixCoordinates.injective (imageAlgebra a).toSubmodule).finrank_eq]
  by_cases h : a = 0
  · subst a
    simpa using zeroImage_finrank
  · simpa [h] using activeImage_finrank h

/-- A nonzero arrow weight can be rescaled to produce the unit matrix entry. At zero there is no
exact lift, so the inverse norm calculation cannot be extended to that parameter. -/
theorem terminal_unit_in_image (a : ℂ) : terminalUnit ∈ imageAlgebra a ↔ a ≠ 0 := by
  constructor
  · intro h ha
    subst a
    have hh := (image_support 0 terminalUnit).mp h 3 2 (by simp [imageSlot])
    have hz : terminalUnit (3 : Fin 4) 2 = (1:ℂ) := by simp [terminalUnit]
    exact one_ne_zero (hz.symm.trans hh)
  · intro ha
    apply (image_support a _).mpr
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [imageSlot,terminalUnit,Matrix.single]

/-- Generic witnesses for the fixed terminal matrix unit have the same
inverse amplification in their actual terminal-arrow coordinate. -/
theorem terminal_preimage_escapes (u : ℕ → QuotientCoordinates ℂ)
    (h : ∀ n, (comparison (StableRepresentation.parameter n : ℂ)
      (familyLinear (StableRepresentation.parameter n : ℂ) (u n))).val = terminalUnit) :
    Tendsto (fun n => ‖(u n).2.1 3‖) atTop atTop := by
  have he (n : ℕ) : ‖(u n).2.1 3‖ = (n : ℝ)+1 := by
    have hp : 0 < StableRepresentation.parameter n := by unfold StableRepresentation.parameter; positivity
    have hn : (StableRepresentation.parameter n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [terminal_preimage_size _ hn _ (h n),Complex.norm_real,Real.norm_of_nonneg hp.le]
    simp [StableRepresentation.parameter]
  rw [funext he]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop


end

end Incidence.DiamondRepresentation
