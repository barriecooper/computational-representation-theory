module

public import CRT.Algebraic.Deformation.Lifting.FourierFrame

@[expose] public section

namespace Incidence.BilinearTensor.Fourier

open ProductWitnessTangent ProjectiveProductPrograms Matrix Filter Topology
noncomputable section

variable {n : ℕ}

/-- A sequence in the original unrestricted slot model. -/
structure Optimal (n : ℕ) where
  size : 2 ≤ n
  height : ℕ → ℕ
  prog : ℕ → TupleProgram (n+n) n (Fin n)
  grows : Tendsto height atTop atTop
  slots : ∀ i, slotHeight (prog i) ≤ height i
  sharp : Tendsto (fun i => (height i:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)) * err (prog i))
    atTop (𝓝 ((n:ℝ)^(-((n:ℝ)/(n-1 : ℝ)))))

namespace Optimal
variable (s : Optimal n)

def M (i : ℕ) : ℝ := s.height i
def E (i : ℕ) : ℝ := err (s.prog i)
def r (i : ℕ) : ℝ := s.E i ^ (1/(n:ℝ))
def U (i : ℕ) := raw (s.prog i)

include s in
theorem npos : 0 < (n:ℝ) := by have := s.size; exact_mod_cast (show 0 < n by omega)

theorem nonneg (i) : 0 ≤ s.E i := dist_nonneg

theorem power (i) : s.r i ^ n = s.E i := by
  have := s.npos
  rw [r,← Real.rpow_mul_natCast (s.nonneg _),one_div,inv_mul_cancel₀ this.ne',Real.rpow_one]

theorem large : ∀ᶠ i in atTop, 1 ≤ s.M i := by
  filter_upwards [s.grows.eventually (eventually_ge_atTop 1)] with i hi
  unfold M
  exact_mod_cast hi

theorem scale : Tendsto (fun i => s.M i ^ 3 * s.r i ^ (n-1)) atTop (𝓝 (n:ℝ)⁻¹) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.size
  have hn0 := s.npos
  have hd : 0 < (n:ℝ)-1 := by linarith
  have h := s.sharp.rpow_const (p := ((n:ℝ)-1)/n) (Or.inr (by positivity))
  rw [← Real.rpow_mul hn0.le,show -((n:ℝ)/(n-1 : ℝ))*(((n:ℝ)-1)/n) = -1 by
    field_simp,Real.rpow_neg_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  change (s.M i ^ (3*(n:ℝ)/(n-1 : ℝ)) * s.E i) ^ _ = s.M i ^ 3 * (s.E i ^ (1/(n:ℝ))) ^ (n-1)
  have hm : 0 ≤ s.M i := Nat.cast_nonneg _
  rw [Real.mul_rpow (by positivity) (s.nonneg i),← Real.rpow_mul hm,
    show 3*(n:ℝ)/(n-1 : ℝ)*(((n:ℝ)-1)/n) = ↑(3:ℕ) by push_cast; field_simp,
    Real.rpow_natCast,← Real.rpow_mul_natCast (s.nonneg i),
    Nat.cast_sub (show 1 ≤ n by have := s.size; omega),Nat.cast_one]
  ring_nf

theorem positive : ∀ᶠ i in atTop, 0 < s.r i := by
  have := s.npos
  filter_upwards [s.scale.eventually_const_lt (by positivity : 0 < (n:ℝ)⁻¹)] with i hi
  apply Real.rpow_pos_of_pos
  refine (s.nonneg i).lt_of_ne ?_
  intro h
  have hn := s.size
  simp only [r,← h,Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0),zero_pow
    (by omega : n-1 ≠ 0)] at hi
  simp at hi

theorem error_limit : Tendsto s.E atTop (𝓝 0) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast s.size
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hm : Tendsto s.M atTop atTop := tendsto_natCast_atTop_atTop.comp s.grows
  apply (s.sharp.div_atTop ((tendsto_rpow_atTop (by positivity :
    0 < 3*(n:ℝ)/(n-1 : ℝ))).comp hm)).congr'
  filter_upwards [s.large] with i hi
  have h0 : 0 < s.M i := by linarith
  exact mul_div_cancel_left₀ _ (by positivity : s.M i ^ (3*(n:ℝ)/(n-1 : ℝ)) ≠ 0)

theorem radius : Tendsto s.r atTop (𝓝 0) := by
  have := s.npos
  unfold r
  simpa only [Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0)] using
    s.error_limit.rpow_const (p := 1/(n:ℝ)) (Or.inr (by positivity))

theorem cubic : Tendsto (fun i => s.E i * s.M i ^ 3) atTop (𝓝 0) := by
  have hn := s.size
  have h := s.scale.mul s.radius
  rw [mul_zero] at h
  apply h.congr
  intro i
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),s.power,mul_comm]

theorem linear : Tendsto (fun i => s.E i * s.M i) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s.cubic ?_ ?_
  · filter_upwards [s.large] with i hi using mul_nonneg (s.nonneg i) (by linarith)
  · filter_upwards [s.large] with i hi using mul_le_mul_of_nonneg_left
      (le_self_pow₀ hi (by decide : 3 ≠ 0)) (s.nonneg i)


theorem cap_limit (K : ℝ) :
    Tendsto (fun i => cap n K (s.E i) (s.M i)) atTop (𝓝 1) := by
  have h := (((s.linear.const_mul (256*n*K)).const_add 1).pow 2).div
    ((s.error_limit.const_mul (4*(n:ℝ))).const_sub 1) (by simp)
  rw [mul_zero,mul_zero,add_zero,sub_zero,one_pow,div_one] at h
  apply h.congr
  intro i
  simp only [Pi.div_apply,cap,mul_assoc]

structure Correction where
  K : ℝ
  A : ℕ → Mat n
  valid : ∀ᶠ i in atTop, Frame s.size (s.U i) (A i) (s.M i) K (s.E i) (s.r i)

theorem exists_correction :
    ∃ c : s.Correction, ∀ᶠ i in atTop, Realizes (s.prog i) (c.A i) (s.M i) c.K := by
  classical
  obtain ⟨K,η,_,hη,h⟩ := finite_frame s.size
  have hl : Tendsto (fun i => n*(K*s.E i)*s.M i) atTop (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using s.linear.const_mul (n*K)
  have hc : Tendsto (fun i => 512*(n:ℝ)^2*(K*s.E i)*s.M i^3) atTop (𝓝 0) := by
    have h := s.cubic.const_mul ((512:ℝ)*(n:ℝ)^2*K)
    rw [mul_zero] at h
    apply h.congr
    intro i
    ring
  have hb := (sharpFactor_limit n s.size s.error_limit).1
  have hev : ∀ᶠ i in atTop, ∃ A, Frame s.size (s.U i) A (s.M i) K (s.E i) (s.r i) ∧
      Realizes (s.prog i) A (s.M i) K := by
    filter_upwards [s.grows.eventually (eventually_ge_atTop 1),s.positive,hl.eventually_lt_const hη,
      hc.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),hb.eventually_lt_const zero_lt_one]
      with i hm hr ht hd ht'
    exact h _ _ _ (s.slots i) hm hr (s.power i) ht.le ht' hd.le
  let P := fun i A => Frame s.size (s.U i) A (s.M i) K (s.E i) (s.r i) ∧
    Realizes (s.prog i) A (s.M i) K
  let A := fun i => if h : ∃ A, P i A then h.choose else 0
  have hv : ∀ᶠ i in atTop, P i (A i) := by
    filter_upwards [hev] with i hi
    unfold A
    rw [dite_eq_left hi]
    exact hi.choose_spec
  exact ⟨⟨K,A,hv.mono fun _ h => h.1⟩,hv.mono fun _ h => h.2⟩


end Optimal
end
end Incidence.BilinearTensor.Fourier
