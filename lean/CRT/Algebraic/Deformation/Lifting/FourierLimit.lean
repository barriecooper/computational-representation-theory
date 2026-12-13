module

public import CRT.Algebraic.Deformation.Lifting.SharpConstant
public import CRT.Algebraic.Deformation.Lifting.FourierMoments

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

/-- Unrestricted full coefficient distance at exactly n products. -/
def fullError (n M : ℕ) := boundedSlotError M (encodeTensor n (truncatedTensor n))

def parallelErrors (n M : ℕ) : Set ℝ :=
  {e | ∃ p : TupleProgram (n+n) n (Fin n), IsParallel p ∧ slotHeight p ≤ M ∧ err p = e}

def parallelError (n M : ℕ) := sInf (parallelErrors n M)

theorem fullError_nonneg (n M : ℕ) : 0 ≤ fullError n M := by
  obtain ⟨p,_,he⟩ := boundedSlotError_attained M (encodeTensor n (truncatedTensor n))
  unfold fullError
  rw [he]
  exact dist_nonneg

theorem parallel_sandwich (n M : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ M) :
    fullError n M ≤ parallelError n M ∧ parallelError n M ≤
      (n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))) * (M:ℝ)^(-(3*(n:ℝ)/(n-1 : ℝ))) := by
  obtain ⟨p,hp,hs,he⟩ := truncated_fourier_bound n M hn hm
  have hmem : err p ∈ parallelErrors n M := ⟨p,hp,hs,rfl⟩
  have hl : fullError n M ∈ lowerBounds (parallelErrors n M) := by
    rintro _ ⟨q,_,hq,rfl⟩
    exact (boundedSlotError_le_iff _ _ _).mpr ⟨q,hq,le_rfl⟩
  exact ⟨le_csInf ⟨_,hmem⟩ hl,(csInf_le ⟨_,hl⟩ hmem).trans he⟩

theorem error_cubic_decay (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => (M:ℝ)^3 * fullError n M) atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := truncated_error_sharp n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  have ht : Tendsto (fun M : ℕ => (M:ℝ)^(-(3/((n:ℝ)-1)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun M => mul_nonneg (by positivity) (fullError_nonneg _ _)) ?_
  filter_upwards [eventually_ge_atTop 1] with M hm
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_left (h M hm).2 (by positivity : 0 ≤ (M:ℝ)^3)).trans_eq
  rw [← Real.rpow_natCast,← Real.rpow_add hm']
  congr 1
  push_cast
  field_simp
  ring

private theorem sharpFactor_limit (n : ℕ) (hn : 2 ≤ n) {E : ℕ → ℝ}
    (he : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun i => tailBound n (E i)) atTop (𝓝 0) ∧
    Tendsto (fun i => sharpFactor n (E i)) atTop (𝓝 1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : Tendsto (fun i => recurrenceCost n * E i) atTop (𝓝 0) := by
    simpa using he.const_mul (recurrenceCost n)
  have hb : Tendsto (fun i => tailBound n (E i)) atTop (𝓝 0) := by
    have hr := hk.rpow_const (p := 1/(n:ℝ)) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0)] at hr
    simpa only [tailBound,zero_add] using hr.add hk
  refine ⟨hb,?_⟩
  have hd := he.const_mul (2*(n:ℝ))
  simpa [sharpFactor] using ((((hd.const_add 1).mul ((hb.const_mul (n:ℝ)).const_add 1)).add
    (hd.const_mul (5*(2*n:ℝ)))).add ((hb.const_mul 2).mul_const (2*n:ℝ))).add
      (hb.mul_const (recurrenceCost n))

theorem sharp_scaled_limit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => n*(M:ℝ)^3 * fullError n M ^ (((n:ℝ)-1)/n)) atTop (𝓝 1) := by
  let θ := ((n:ℝ)-1)/n
  let E := fullError n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hθ : 0 < θ := div_pos hd hn0
  obtain ⟨K,η,_,hη,h⟩ := finite_sharp_lower n hn
  have h₃ := error_cubic_decay n hn
  have h₁ : Tendsto (fun M : ℕ => (M:ℝ)*E M) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
      (Eventually.of_forall fun M => mul_nonneg (by positivity) (fullError_nonneg _ _)) ?_
    filter_upwards [eventually_ge_atTop 1] with M hm
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast hm) (by decide))
      (fullError_nonneg _ _)
  have h₀ : Tendsto E atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (Eventually.of_forall (fullError_nonneg n)) ?_
    filter_upwards [eventually_ge_atTop 1] with M hm
    exact le_mul_of_one_le_left (fullError_nonneg _ _) (by exact_mod_cast hm)
  obtain ⟨hb,hf⟩ := sharpFactor_limit n hn h₀
  let S (M : ℕ) := (1+256*n*K*((M:ℝ)*E M))^2
  let A (M : ℕ) := S M * sharpFactor n (E M)^θ
  let B (M : ℕ) := 1-4*n*E M - n*((M:ℝ)^3*E M)*(S M*recurrenceCost n+512*K)
  have hs : Tendsto S atTop (𝓝 1) := by
    simpa [S] using ((h₁.const_mul (256*n*K)).const_add 1).pow 2
  have ha : Tendsto A atTop (𝓝 1) := by
    simpa [A] using hs.mul (hf.rpow_const (p := θ) (Or.inl one_ne_zero))
  have ht : Tendsto B atTop (𝓝 1) := by
    simpa [B,E] using ((h₀.const_mul (4*n:ℝ)).const_sub 1).sub
      ((h₃.const_mul (n:ℝ)).mul ((hs.mul_const (recurrenceCost n)).add_const (512*K)))
  have hl : Tendsto (fun M => B M / A M) atTop (𝓝 1) := by
    simpa [Pi.div_def] using ht.div ha one_ne_zero
  have hk : Tendsto (fun M : ℕ => n*K*((M:ℝ)*E M)) atTop (𝓝 0) := by
    simpa using h₁.const_mul (n*K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,hb.eventually_lt_const zero_lt_one,
      hk.eventually_lt_const hη,ha.eventually_const_lt zero_lt_one] with M hm htail hsmall hpos
    obtain ⟨p,hs',he⟩ := boundedSlotError_attained M (encodeTensor n (truncatedTensor n))
    change E M = err p at he
    have hh := h p M hs' hm (by rw [← he]; linarith) (by rwa [← he])
    rw [← he,lastBound,Real.mul_rpow (sharpFactor_nonneg n (fullError_nonneg n M))
      (fullError_nonneg n M)] at hh
    apply (div_le_iff₀ hpos).mpr
    change B M ≤ n*(M:ℝ)^3 * (E M)^θ * A M
    unfold B A S θ
    linarith only [hh]
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
    have hu := truncated_unrestricted_fourier_bound n M hn hm
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (fullError_nonneg n M) hu hθ.le)
      (by positivity : 0 ≤ n*(M:ℝ)^3)).trans_eq
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hn0.le,
      ← Real.rpow_mul hm0.le,show -((n:ℝ)/(n-1 : ℝ))*θ = -1 by unfold θ; field_simp,
      show -(3*(n:ℝ)/(n-1 : ℝ))*θ = -(↑(3:ℕ) : ℝ) by unfold θ; push_cast; field_simp,
      Real.rpow_neg_one,Real.rpow_neg hm0.le,Real.rpow_natCast]
    field_simp

/-- The sharp leading constant in ordinary full coefficient sup distance,
with integer raw slot height and exactly n unrestricted products. -/
theorem full_error_limit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => (M:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)) * fullError n M)
      atTop (𝓝 ((n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))))) := by
  let β := (n:ℝ)/(n-1 : ℝ)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have h := ((sharp_scaled_limit n hn).rpow_const (p := β) (Or.inl one_ne_zero)).const_mul
    ((n:ℝ)^(-β))
  rw [Real.one_rpow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with M hm
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  have hE := fullError_nonneg n M
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hn0.le (by positivity),
    ← Real.rpow_mul (fullError_nonneg n M),← Real.rpow_natCast_mul hm0.le,
    show (((n:ℝ)-1)/n)*β = 1 by unfold β; field_simp,Real.rpow_one,Real.rpow_neg hn0.le,
    show (↑(3:ℕ) : ℝ)*β = 3*(n:ℝ)/(n-1 : ℝ) by unfold β; push_cast; ring]
  field_simp

theorem parallel_error_limit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => (M:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)) * parallelError n M)
      atTop (𝓝 ((n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (full_error_limit n hn) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hm
    exact mul_le_mul_of_nonneg_left (parallel_sandwich n M hn hm).1 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
    apply (mul_le_mul_of_nonneg_left (parallel_sandwich n M hn hm).2
      (by positivity : 0 ≤ (M:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)))).trans_eq
    rw [Real.rpow_neg hm0.le]
    field_simp

end
end Incidence.BilinearTensor
