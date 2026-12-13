module

public import CRT.Algebraic.Deformation.Lifting.SharpMinor

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix
noncomputable section

def recurrenceCost (n : ℕ) : ℝ := 2^n * 576 * (2*n : ℝ)

def tailBound (n : ℕ) (ε : ℝ) :=
  (recurrenceCost n * ε) ^ (1/(n:ℝ)) + recurrenceCost n * ε

def sharpFactor (n : ℕ) (ε : ℝ) :=
  let b := tailBound n ε
  let d := 2*n*ε
  (1+d)*(1+n*b) + 5*(2*n)*d + 2*b*(2*n) + b*recurrenceCost n

def lastBound (n : ℕ) (ε : ℝ) :=
  (sharpFactor n ε * ε) ^ (((n:ℝ)-1)/n) + recurrenceCost n * ε

variable {n : ℕ}

private theorem row_tail (hn : 2 ≤ n) (a : Fin n → ℂ) (ha : ‖a‖ = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hb : tailBound n ε < 1)
    (r : ℂ) (hr : ‖r‖^n ≤ recurrenceCost n * ε)
    (he : ∀ j : Fin n, ‖a j - r^j.val * a ⟨0,by omega⟩‖ ≤ recurrenceCost n * ε) :
    ‖a ⟨0,by omega⟩‖ = 1 ∧ (∀ j : Fin n, 0 < j.val → ‖a j‖ ≤ tailBound n ε) ∧
      ∑ i, ‖a i‖ ≤ 1 + n * tailBound n ε := by
  let z : Fin n := ⟨0,by omega⟩
  have hK : 0 ≤ recurrenceCost n := by unfold recurrenceCost; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ 1/(n:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (norm_nonneg r),mul_one_div_cancel hn'.ne',Real.rpow_one] at ht
  have hr' : ‖r‖ ≤ 1 := by unfold tailBound at hb; linarith [mul_nonneg hK hε]
  have h₀ := (norm_le_pi_norm a z).trans_eq ha
  have hh (j : Fin n) (hj : 0 < j.val) : ‖a j‖ ≤ tailBound n ε := by
    have hl := norm_sub_norm_le (a j) (r^j.val * a z)
    rw [norm_mul,norm_pow] at hl
    have hp : ‖r‖^j.val * ‖a z‖ ≤ (recurrenceCost n * ε) ^ (1/(n:ℝ)) :=
      (mul_le_of_le_one_right (by positivity) h₀).trans
        ((pow_le_of_le_one (norm_nonneg _) hr' (by omega)).trans ht)
    unfold tailBound
    linarith only [hp,hl,he j]
  have ht' : 0 ≤ tailBound n ε := by unfold tailBound; positivity
  refine ⟨le_antisymm h₀ ?_,hh,?_⟩
  · have hx : ‖a‖ ≤ max ‖a z‖ (tailBound n ε) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      by_cases hi : i = z
      · rw [hi]; exact le_max_left _ _
      · exact (hh i (by have hz : z.val = 0 := rfl; omega)).trans (le_max_right _ _)
    rw [ha] at hx
    exact (le_max_iff.mp hx).resolve_right hb.not_ge
  · calc
      _ ≤ ∑ i : Fin n, ((if i = z then 1 else 0 : ℝ) + tailBound n ε) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · subst i; linarith
        · simpa using hh i (by have hz : z.val = 0 := rfl; omega)
      _ = _ := by simp [Finset.sum_add_distrib]

private theorem terminal_estimate (a b c d u v : ℂ) (δ E B : ℝ)
    (hd : 0 ≤ δ) (ha : ‖a‖ ≤ 1+δ) (hd' : ‖d‖ ≤ E)
    (hu : ‖u-c‖ ≤ δ) (hv : ‖v-b‖ ≤ δ) (hu' : ‖u‖ ≤ B) (hv' : ‖v‖ ≤ B)
    (hm : ‖a*d-b*c‖ ≤ 4*δ^2) :
    ‖u‖ * ‖v‖ ≤ (1+δ)*E + 5*δ^2 + 2*B*δ := by
  have h := norm_sub_norm_le (b*c) (a*d)
  rw [norm_sub_rev,norm_mul,norm_mul] at h
  have h₁ := mul_le_mul ha hd' (norm_nonneg _) (by positivity)
  have h₂ : ‖c‖ ≤ B+δ := by
    have hx := norm_sub_norm_le c u
    rw [norm_sub_rev] at hx
    linarith
  have h₃ := mul_le_mul_of_nonneg_right ((norm_sub_norm_le u c).trans hu) (norm_nonneg v)
  have h₄ := mul_le_mul_of_nonneg_right ((norm_sub_norm_le v b).trans hv) (norm_nonneg c)
  linarith only [h,hm,h₁,h₃,h₄,mul_le_mul_of_nonneg_left hv' hd,mul_le_mul_of_nonneg_left h₂ hd]

theorem sharp_row_profile (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (a : Fin n → ℂ) (ha : ‖a‖ = 1) (hp : 1/2 ≤ ‖a ⟨0,by omega⟩‖)
    (hr : (observed p a).rank ≤ 2) (F G : Blocks n → ℂ)
    (he : ∀ i j, observed p a i j = F i * G j + G i * F j)
    (hs : 2*n*err p ≤ 1) (hb : tailBound n (err p) < 1) :
    ‖a ⟨0,by omega⟩‖ = 1 ∧ ‖a ⟨n-1,by omega⟩‖ ≤ lastBound n (err p) ∧
      ‖a ⟨1,by omega⟩ / a ⟨0,by omega⟩‖^n ≤ sharpFactor n (err p) * err p ∧
      ∀ j : Fin n, ‖a j - (a ⟨1,by omega⟩ / a ⟨0,by omega⟩)^j.val * a ⟨0,by omega⟩‖ ≤
        recurrenceCost n * err p := by
  let z : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  let l : Fin n := ⟨n-1,by omega⟩
  let ε := err p
  let δ := 2*n*ε
  let r := a i / a z
  let D := observed p a
  have hε : 0 ≤ ε := dist_nonneg
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hh (u v) : ‖truncatedDilation a u v - D u v‖ ≤ δ := by
    simpa [δ,ε,D,ha] using observed_error hn p a u v
  obtain ⟨hpow,hrec⟩ := truncatedHankel_recurrence n hn a D δ hd hs ha.le hp hr hh
  have hK : 0 ≤ recurrenceCost n := by unfold recurrenceCost; positivity
  have ht (j : Fin n) : ‖a j - r^j.val * a z‖ ≤ recurrenceCost n * ε := by
    have h := hrec j.val j.isLt.le
    rw [show truncatedWeight a j.val = a j by simp [truncatedWeight,j.isLt],
      show truncatedWeight a 0 = a z by simp [truncatedWeight,z,show 0 < n by omega]] at h
    apply h.trans
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) j.isLt.le) hd
    unfold recurrenceCost
    unfold δ at hd h'
    linarith only [hd,h',mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) hd]
  have hr' : ‖r‖^n ≤ recurrenceCost n * ε := by
    apply hpow.trans
    unfold recurrenceCost δ
    exact le_of_eq (by ring)
  obtain ⟨hz,htail,hsum⟩ := row_tail hn a ha ε hε hb r hr' ht
  have hu := htail i (by exact Nat.zero_lt_one)
  have hv := htail l (by unfold l; simp; omega)
  let b := tailBound n ε
  have hmix : ‖D (.inr z) (.inr z)‖ ≤ δ := by
    simpa [truncatedDilation] using hh (.inr z) (.inr z)
  have hm := mixed_wedge_bound F G (.inl z) (.inl i) (.inr z) (.inr l) δ hd D he
    (by simpa [truncatedDilation] using hh (.inl z) (.inl z))
    (by simpa [truncatedDilation] using hh (.inl i) (.inl i))
    (by simpa [truncatedDilation] using hh (.inl z) (.inl i)) hmix
    (by simpa [truncatedDilation] using hh (.inr l) (.inr l))
    (by simpa [truncatedDilation] using hh (.inr z) (.inr l))
  have hz' : ‖a z‖ = 1 := hz
  have h₀ : ‖D (.inl z) (.inr z)‖ ≤ 1+δ := by
    have h := hh (.inl z) (.inr z)
    rw [show truncatedDilation a (.inl z) (.inr z) = a z by
      simp [truncatedDilation,truncatedHankel,truncatedWeight,z,show 0 < n by omega],norm_sub_rev] at h
    linarith [norm_sub_norm_le (D (.inl z) (.inr z)) (a z)]
  have hterm : ‖D (.inl i) (.inr l)‖ ≤ (1+n*b)*ε := by
    have h := observed_mixed_error hn p a i l
    rw [show i.val+l.val = n by unfold i l; simp; omega,show truncatedWeight a n = 0 by
      simp [truncatedWeight],zero_sub,norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsum hε)
  have h₁ : ‖a i-D (.inl i) (.inr z)‖ ≤ δ := by
    simpa [truncatedDilation,truncatedHankel,truncatedWeight,z,i.isLt] using hh (.inl i) (.inr z)
  have h₂ : ‖a l-D (.inl z) (.inr l)‖ ≤ δ := by
    simpa [truncatedDilation,truncatedHankel,truncatedWeight,z,l.isLt] using hh (.inl z) (.inr l)
  have hx := terminal_estimate _ _ _ _ _ _ δ _ b hd h₀ hterm h₁ h₂ hu hv hm
  have hu' : ‖r‖ = ‖a i‖ := by simp [r,hz']
  have hv' := norm_sub_norm_le (r^(n-1)*a z) (a l)
  rw [norm_sub_rev,norm_mul,norm_pow,hz',mul_one] at hv'
  have ht' : ‖a l-r^(n-1)*a z‖ ≤ recurrenceCost n*ε := ht l
  have hsharp : ‖r‖^n ≤ sharpFactor n ε * ε := by
    have hh' := mul_le_mul_of_nonneg_left (hv'.trans ht') (norm_nonneg r)
    have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg hK hε)
    rw [mul_sub,← pow_succ',show n-1+1=n by omega,hu'] at hh'
    change _ ≤ ((1+δ)*(1+n*b)+5*(2*n)*δ+2*b*(2*n)+b*recurrenceCost n)*ε
    change ‖a i‖ ≤ b at hu
    unfold δ at hx ⊢
    change ‖a i‖ * _ ≤ b * _ at h₃
    rw [hu']
    linarith only [hx,hh',h₃]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hw := Real.rpow_le_rpow (by positivity) hsharp
    (show 0 ≤ ((n:ℝ)-1)/n from div_nonneg (by linarith) (by positivity))
  rw [← Real.rpow_natCast_mul (norm_nonneg r),
    show (n:ℝ)*(((n:ℝ)-1)/n) = ↑(n-1 : ℕ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp,Real.rpow_natCast] at hw
  refine ⟨hz,?_,hsharp,ht⟩
  have hl := (norm_sub_norm_le _ _).trans ht'
  rw [norm_mul,norm_pow,hz',mul_one] at hl
  exact (sub_le_iff_le_add'.mp hl).trans (add_le_add_left hw _)

theorem sharp_row (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (a : Fin n → ℂ) (ha : ‖a‖ = 1) (hp : 1/2 ≤ ‖a ⟨0,by omega⟩‖)
    (hr : (observed p a).rank ≤ 2) (F G : Blocks n → ℂ)
    (he : ∀ i j, observed p a i j = F i * G j + G i * F j)
    (hs : 2*n*err p ≤ 1) (hb : tailBound n (err p) < 1) :
    ‖a ⟨0,by omega⟩‖ = 1 ∧ ‖a ⟨n-1,by omega⟩‖ ≤ lastBound n (err p) := by
  obtain ⟨hz,ht,_⟩ := sharp_row_profile hn p a ha hp hr F G he hs hb
  exact ⟨hz,ht⟩

end
end Incidence.BilinearTensor
