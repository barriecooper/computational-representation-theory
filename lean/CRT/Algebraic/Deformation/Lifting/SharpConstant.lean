module

public import CRT.Algebraic.Deformation.Lifting.ControlledReadout
public import CRT.Algebraic.Deformation.Lifting.SharpRow

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

variable {n M : ℕ} {p : TupleProgram (n+n) n (Fin n)}

theorem sharpFactor_nonneg (n : ℕ) {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ sharpFactor n ε := by
  unfold sharpFactor tailBound recurrenceCost
  dsimp
  positivity

theorem gate_profile (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (hp : ∀ (a : Fin n → ℂ), ‖a‖ = 1 → (observed p a).rank ≤ 2 → 1/2 ≤ ‖a ⟨0,by omega⟩‖)
    (hs : 2*n*err p ≤ 1) (hb : tailBound n (err p) < 1)
    (a : Fin n → ℂ) (f g : Polynomials (n+n))
    (hq : part p 2 a = homogeneousComponent 1 f * homogeneousComponent 1 g)
    (B : ℝ) (hf : ∀ i, ‖linearPart f i‖ ≤ B) (hg : ∀ i, ‖linearPart g i‖ ≤ B) (ha : a ≠ 0) :
    let w := (‖a‖ : ℂ)⁻¹ • a
    let z : Fin n := ⟨0,by omega⟩
    let r := w ⟨1,by omega⟩ / w z
    (1-4*n*err p)*‖a‖ ≤ B^2 ∧ ‖a ⟨n-1,by omega⟩‖ ≤ ‖a‖ * lastBound n (err p) ∧
    ‖w z‖ = 1 ∧ ‖r‖^n ≤ sharpFactor n (err p) * err p ∧
    ∀ j : Fin n, ‖w j - r^j.val * w z‖ ≤ recurrenceCost n * err p := by
  have hε : 0 ≤ err p := dist_nonneg
  let s := (‖a‖ : ℂ)⁻¹
  let w := s • a
  let F := s • slopes n f
  let G := slopes n g
  have hs' : ‖s‖ = ‖a‖⁻¹ := by simp [s]
  have hnz := norm_pos_iff.mpr ha
  have hw : ‖w‖ = 1 := by rw [show w = s • a from rfl,norm_smul,hs',inv_mul_cancel₀ hnz.ne']
  have he : observed p w = s • observed p a := by
    simp only [w,observed,part,combination,Pi.smul_apply,smul_eq_mul,mul_smul,
      ← Finset.smul_sum,map_smul,Matrix.submatrix_smul]
  obtain ⟨hr,hh⟩ := observe_rank p a f g hq
  have hr' : (observed p w).rank ≤ 2 := by
    rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (inv_ne_zero (by exact_mod_cast hnz.ne')))]
    exact hr
  have hD (i j) : observed p w i j = F i*G j + G i*F j := by
    rw [he,Matrix.smul_apply,smul_eq_mul,hh]
    simp only [F,G,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨hz,ht,hsharp,hrc⟩ := sharp_row_profile hn p w hw (hp w hw hr') hr' F G hD hs hb
  let z : Fin n := ⟨0,by omega⟩
  let x : Blocks n := .inl z
  let y : Blocks n := .inr z
  let d := 2*n*err p
  have hd : 0 ≤ d := by unfold d; positivity
  have hobs (i j) := observed_error hn p w i j
  simp only [hw,mul_one] at hobs
  have hh₁ : ‖F x*G x + G x*F x‖ ≤ d := by
    rw [← hD]; simpa [truncatedDilation,x] using hobs x x
  have hh₂ : ‖F y*G y + G y*F y‖ ≤ d := by
    rw [← hD]; simpa [truncatedDilation,y] using hobs y y
  have hprod (i j) : ‖F i * G j‖ ≤ ‖s‖ * B^2 := by
    rw [norm_mul,show F i = s * slopes n f i from rfl,norm_mul,mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _) (hg _) (norm_nonneg _)
      ((norm_nonneg _).trans (hf (finSumFinEquiv i)))) (norm_nonneg _)
  have htop := small_cross _ _ _ _ d _ hd hh₁ hh₂ (hprod x y) (by rw [mul_comm]; exact hprod y x)
  rw [← hD,hs'] at htop
  have he₀ := hobs x y
  rw [show truncatedDilation w x y = w z by
    simp [truncatedDilation,truncatedHankel,truncatedWeight,x,y,z,show 0 < n by omega]] at he₀
  have h₀ : 1-4*n*err p ≤ ‖a‖⁻¹ * B^2 := by
    have hm := (norm_sub_norm_le _ _).trans he₀
    change ‖w z‖ = 1 at hz
    unfold d at htop
    linarith only [hz,hm,htop]
  rw [le_inv_mul_iff₀ hnz,mul_comm] at h₀
  change ‖s*a ⟨n-1,by omega⟩‖ ≤ _ at ht
  rw [norm_mul,hs',inv_mul_le_iff₀ hnz] at ht
  exact ⟨h₀,ht,hz,hsharp,hrc⟩

private theorem gate_last (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (hp : ∀ (a : Fin n → ℂ), ‖a‖ = 1 → (observed p a).rank ≤ 2 → 1/2 ≤ ‖a ⟨0,by omega⟩‖)
    (hs : 2*n*err p ≤ 1) (hb : tailBound n (err p) < 1)
    (a : Fin n → ℂ) (f g : Polynomials (n+n))
    (hq : part p 2 a = homogeneousComponent 1 f * homogeneousComponent 1 g)
    (B : ℝ) (hf : ∀ i, ‖linearPart f i‖ ≤ B) (hg : ∀ i, ‖linearPart g i‖ ≤ B) :
    (1-4*n*err p)*‖a ⟨n-1,by omega⟩‖ ≤ B^2 * lastBound n (err p) := by
  have hε : 0 ≤ err p := dist_nonneg
  have hl : 0 ≤ lastBound n (err p) := by
    have := sharpFactor_nonneg n hε
    unfold lastBound recurrenceCost
    positivity
  by_cases ha : a = 0
  · rw [ha,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) hl
  obtain ⟨h₀,ht,_⟩ := gate_profile hn p hp hs hb a f g hq B hf hg ha
  by_cases h : 0 ≤ 1-4*n*err p
  · apply (mul_le_mul_of_nonneg_left ht h).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ hl
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (norm_nonneg _)).trans
      (mul_nonneg (sq_nonneg _) hl)

/-- A finite inequality with unit leading factor for the unrestricted
coefficient error. All residual terms are displayed before taking limits. -/
theorem finite_sharp_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ K η : ℝ, 1 ≤ K ∧ 0 < η ∧
    ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ), slotHeight p ≤ M → 1 ≤ M →
      n*(K*err p)*M ≤ η → tailBound n (err p) < 1 →
      1-4*n*err p ≤ n*(M:ℝ)^3 *
        ((1+256*n*(K*err p)*M)^2 * lastBound n (err p) + 512*(K*err p)) := by
  obtain ⟨K,hK,h⟩ := measurement_cost n hn
  obtain ⟨η,hη,_,hp⟩ := truncatedHankel_leading_pivot n (by omega)
  refine ⟨K,min η (1/256),hK,by positivity,?_⟩
  intro p M hs hm ht hb
  let δ := K*err p
  have hε : 0 ≤ err p := dist_nonneg
  have hd : 0 ≤ δ := mul_nonneg (by linarith) hε
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hd' : δ ≤ n*δ*M := (le_mul_of_one_le_left hd (by linarith : (1:ℝ) ≤ n)).trans
    (le_mul_of_one_le_right (by positivity) hm')
  have hδ := hd'.trans (ht.trans (min_le_right _ _))
  have he := (h p).polar
  change 2*n*err p ≤ δ at he
  have hu := raw_invertible hn p hs (by linarith)
  have hx (a : Fin n → ℂ) (ha : ‖a‖ = 1) (hr : (observed p a).rank ≤ 2) :
      1/2 ≤ ‖a ⟨0,by omega⟩‖ := by
    apply hp a _ ha hr
    intro i j
    have hh := observed_error hn p a i j
    rw [ha,mul_one] at hh
    exact hh.trans (he.trans (hd'.trans (ht.trans (min_le_left _ _))))
  let l : Fin n := ⟨n-1,by omega⟩
  let B := (M:ℝ) + 256*n*δ*(M:ℝ)^2
  let C := 1-4*n*err p
  have hC : 0 ≤ C := by unfold C; linarith
  have hlast (j) : C * ‖(raw p)⁻¹ j l‖ ≤ B^2 * lastBound n (err p) + 512*δ*(M:ℝ)^2 := by
    obtain ⟨f,g,a,hq,hf,hg,ha⟩ := corrected_gate hn hs hm (h p) hd (by linarith)
      (ht.trans (min_le_right _ _)) j
    have hh := gate_last hn p hx (by linarith) hb a f g hq B hf hg
    have hz := (norm_sub_norm_le _ _).trans (ha l)
    have hz' := mul_le_mul_of_nonneg_left hz hC
    have hle : C ≤ 1 := by unfold C; exact sub_le_self _ (by positivity)
    change C * ‖a l‖ ≤ _ at hh
    linarith only [hh,hz',mul_le_mul_of_nonneg_right hle
      (show 0 ≤ 512*δ*(M:ℝ)^2 by positivity)]
  have hv : ∑ j, raw p l j * (raw p)⁻¹ j l = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv (raw p) hu) l) l
  calc
    C = C * ‖∑ j, raw p l j * (raw p)⁻¹ j l‖ := by rw [hv,norm_one,mul_one]
    _ ≤ C * ∑ j, ‖raw p l j * (raw p)⁻¹ j l‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC
    _ ≤ ∑ _ : Fin n, (M:ℝ)*(B^2*lastBound n (err p)+512*δ*(M:ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,mul_left_comm]
      exact mul_le_mul ((slotHeight_le_iff p M).mp hs (.inr (l,registerSlot j)))
        (hlast j) (by positivity) (by positivity)
    _ = _ := by simp [B,δ]; ring

end
end Incidence.BilinearTensor
