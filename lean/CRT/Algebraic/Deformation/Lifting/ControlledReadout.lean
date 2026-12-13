module

public import CRT.Algebraic.Deformation.Lifting.QuadraticCompiler

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

variable {n M : ℕ} {δ : ℝ} {p : TupleProgram (n+n) n (Fin n)}

theorem corrected_gate (hn : 2 ≤ n) (hs : slotHeight p ≤ M) (hm : 1 ≤ M)
    (h : Measurements p δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1/128) (ht : n*δ*M ≤ 1/256)
    (j : Fin n) :
    ∃ (f g : Polynomials (n+n)) (a : Fin n → ℂ),
      part p 2 a = homogeneousComponent 1 f * homogeneousComponent 1 g ∧
      (∀ i, ‖linearPart f i‖ ≤ M + 256*n*δ*(M:ℝ)^2) ∧
      (∀ i, ‖linearPart g i‖ ≤ M + 256*n*δ*(M:ℝ)^2) ∧
      ∀ i, ‖(raw p)⁻¹ j i - a i‖ ≤ 512*δ*(M:ℝ)^2 := by
  have hi := raw_invertible hn p hs (h.polar.trans_lt (by linarith))
  obtain ⟨f,g,u,v,hdata,_,hf,hg,_,_,hcf,hcg,hu,hv,_⟩ :=
    gate_rigidity hn hs hm h hd hd' ht j
  obtain ⟨f',g',u',v',he,_,_,_,_,hq,_⟩ := gate_equations p hs hi j
  rw [hdata] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,he₁,he₂⟩ := he
  have hinj : Function.Injective (fun w => w ᵥ* raw p) := by
    intro x y hxy
    have hz := congrArg (fun z => z ᵥ* (raw p)⁻¹) hxy
    simpa only [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hi,Matrix.vecMul_one] using hz
  obtain rfl := hinj he₁
  obtain rfl := hinj he₂
  have hδ : δ ≤ M := by
    have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
    linarith
  have hl (q : Polynomials (n+n)) (w : Fin n → ℂ)
      (hw : Operand p.program.registers M q (w ᵥ* raw p)) (hb : ‖w‖ ≤ 128*δ*M) (i) :
      ‖linearPart q i‖ ≤ M + 256*n*δ*(M:ℝ)^2 := by
    apply (operand_bound (raw p) w (fun j => linearPart (p.program.registers j) i)
      (fun j => linearPart (p.output j) i) _ (fun j => (h.linear _ _).trans hδ)
      (fun j => (raw_operands p hs j).linear _) (hw.linear _)).trans
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (n:ℝ)*M by positivity)]
  refine ⟨f,g,_,hq,hl f u hf hu,hl g v hg hv,fun i => ?_⟩
  simp only [corrected,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_sub_eq_add_sub]
  have hb (c : ℂ) (w : Fin n → ℂ) (hc : ‖c‖ ≤ 2*M) (hw : ‖w‖ ≤ 128*δ*M) :
      ‖c*w i‖ ≤ 256*δ*(M:ℝ)^2 := by
    rw [norm_mul]
    apply (mul_le_mul hc ((norm_le_pi_norm _ _).trans hw) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  rw [add_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans (by linarith [hb _ _ hcf hv,hb _ _ hcg hu])

theorem corrected_readout (U A : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit U.det)
    (hm : ∀ i j, ‖U i j‖ ≤ (M:ℝ)) (hd : 0 ≤ δ)
    (hc : ∀ i j, ‖U⁻¹ i j - A i j‖ ≤ 512*δ*(M:ℝ)^2)
    (ht : 512*(n:ℝ)^2*δ*(M:ℝ)^3 ≤ 1/2) :
    (∀ i j, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j - (U*A) i j‖ ≤ 512*n*δ*(M:ℝ)^3) ∧
    IsUnit A.det ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ M + 1024*(n:ℝ)^2*δ*(M:ℝ)^4 := by
  let d := 512*n*δ*(M:ℝ)^3
  have hd' : 0 ≤ d := by unfold d; positivity
  have he (i j) : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j - (U*A) i j‖ ≤ d := by
    rw [← Matrix.sub_apply,← Matrix.mul_nonsing_inv U hu,← mul_sub,Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin n, (M:ℝ)*(512*δ*(M:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul,Matrix.sub_apply]
        exact mul_le_mul (hm _ _) (hc _ _) (norm_nonneg _) (by positivity)
      _ = d := by simp [d]; ring
  have ht' : (n:ℝ)*d ≤ 1/2 := by unfold d; linarith
  have hb (x) := norm_near_identity_mulVec (U*A) x d hd' he
  have ha : IsUnit A.det := by
    by_contra h
    obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (show (U*A).det = 0 by rw [Matrix.det_mul,not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h),mul_zero])
    have hh := hb x
    rw [hz,sub_zero] at hh
    linarith [norm_pos_iff.mpr hx,mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]
  refine ⟨he,ha,fun i j => ?_⟩
  let x := A⁻¹.col j
  have hx : (U*A) *ᵥ x = U.col j := by
    change ((U*A)*A⁻¹).col j = _
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ha,Matrix.mul_one]
  have hh := hb x
  rw [hx] at hh
  have hm' : ‖U.col j‖ ≤ M := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => hm i j
  have h₂ : ‖x‖ ≤ 2*M := by
    linarith [norm_sub_norm_le x (U.col j),mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]
  apply (norm_le_pi_norm x i).trans
  have h₃ := hh.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  unfold d at h₃
  linarith [norm_sub_norm_le x (U.col j)]

/-- Finite small-error reconstruction. The comparison is for the quadratic
part and raw complex magnitudes, before rounding to an integer height. -/
theorem controlled_quadratic (hn : 2 ≤ n) (hs : slotHeight p ≤ M) (hm : 1 ≤ M)
    (h : Measurements p δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1/128) (ht : n*δ*M ≤ 1/256)
    (hc : 512*(n:ℝ)^2*δ*(M:ℝ)^3 ≤ 1/2) :
    ∃ q : TupleProgram (n+n) n (Fin n), IsParallel q ∧
      (∀ s, ‖slotValue q s‖ ≤ M + 1024*(n:ℝ)^2*δ*(M:ℝ)^4) ∧
      (∀ i, q.output i = homogeneousComponent 2 (p.output i)) ∧ err q ≤ err p := by
  choose f g a he hf hg ha using corrected_gate hn hs hm h hd hd' ht
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of a
  have hu := raw_invertible hn p hs (h.polar.trans_lt (by linarith))
  have hw (i j) : ‖raw p i j‖ ≤ (M:ℝ) :=
    (slotHeight_le_iff _ _).mp hs (.inr (i,registerSlot j))
  obtain ⟨_,hi,hr⟩ := corrected_readout (raw p) A hu hw hd ha hc
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (M:ℝ) + 256*n*δ*(M:ℝ)^2 ≤ M + 1024*(n:ℝ)^2*δ*(M:ℝ)^4 := by
    gcongr
    · norm_num
    · nlinarith
    · norm_num
  obtain ⟨q,hq,hb',ho⟩ := compile_quadratic p f g A hi he _ (by positivity)
    (fun j i => (hf j i).trans hb) (fun j i => (hg j i).trans hb) hr
  exact ⟨q,hq,hb',ho,quadratic_error ho⟩

end
end Incidence.BilinearTensor
