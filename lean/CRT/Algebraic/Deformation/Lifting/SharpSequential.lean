module

public import CRT.Algebraic.Deformation.Lifting.CubicReadout

/-!
The sharp fixed-length error law for full truncated multiplication. Small cubic residuals
control the inverse readout correction. Larger errors are handled separately without an
invertibility hypothesis.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

variable {n M : ℕ} {p : TupleProgram (n+n) n (Fin n)} {δ : ℝ}

/-- The measurements needed from the full coefficient error. -/
structure Measurements (p : TupleProgram (n+n) n (Fin n)) (δ : ℝ) : Prop where
  polar : 2*n*err p ≤ δ
  constant : ∀ i, ‖(p.output i).coeff 0‖ ≤ δ
  linear : ∀ i j, ‖linearPart (p.output i) j‖ ≤ δ
  cubic : ∀ a i j k, ‖third i j k (part p 3 a)‖ ≤ δ*‖a‖

theorem measurement_cost (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : TupleProgram (n+n) n (Fin n), Measurements p (K*err p) := by
  obtain ⟨K,hK,h⟩ := errors n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨K,by linarith,fun p => ⟨mul_le_mul_of_nonneg_right hK dist_nonneg,
    (h p).1,(h p).2.1,(h p).2.2⟩⟩

private theorem absorb_operand (hs : slotHeight p ≤ M) (hm : 1 ≤ M)
    (h : Measurements p δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1/128) (ht : n*δ*M ≤ 1/256)
    (f : Polynomials (n+n)) (u : Fin n → ℂ)
    (hf : Operand p.program.registers M f (u ᵥ* raw p))
    (hu : ‖u‖ ≤ 64*δ*‖slopes n f‖) :
    ‖slopes n f‖ ≤ 2*M ∧ ‖f.coeff 0‖ ≤ 2*M ∧ ‖u‖ ≤ 128*δ*M := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hδ : δ ≤ M := by linarith
  have hb : ‖slopes n f‖ ≤ M + n*‖u‖*(2*M) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact operand_bound (raw p) u (fun j => linearPart (p.program.registers j) (finSumFinEquiv i))
      (fun j => linearPart (p.output j) (finSumFinEquiv i)) _
      (fun j => (h.linear _ _).trans hδ) (fun j => (raw_operands p hs j).linear _) (hf.linear _)
  have hc := operand_bound (raw p) u (fun j => (p.program.registers j).coeff 0)
    (fun j => (p.output j).coeff 0) _ (fun j => (h.constant j).trans hδ)
    (fun j => (raw_operands p hs j).constant) hf.constant
  have ha : n*‖u‖*(2*M) ≤ ‖slopes n f‖/2 := by
    linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg (slopes n f)),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ)*M by positivity)]
  exact ⟨by linarith,by linarith,by
    linarith only [hu,mul_le_mul_of_nonneg_left (show ‖slopes n f‖ ≤ 2*M by linarith) hd]⟩

/-- Quantitative rigidity for any gate in the small-error regime. -/
theorem gate_rigidity (hn : 2 ≤ n) (hs : slotHeight p ≤ M) (hm : 1 ≤ M)
    (h : Measurements p δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1/128) (ht : n*δ*M ≤ 1/256)
    (j : Fin n) :
    ∃ (f g : Polynomials (n+n)) (u v : Fin n → ℂ),
      gateData p.program j = (f,g,u ᵥ* raw p,v ᵥ* raw p) ∧
      p.program.registers j = f*g ∧
      Operand p.program.registers M f (u ᵥ* raw p) ∧
      Operand p.program.registers M g (v ᵥ* raw p) ∧
      ‖slopes n f‖ ≤ 2*M ∧ ‖slopes n g‖ ≤ 2*M ∧ ‖f.coeff 0‖ ≤ 2*M ∧ ‖g.coeff 0‖ ≤ 2*M ∧
      ‖u‖ ≤ 128*δ*M ∧ ‖v‖ ≤ 128*δ*M ∧
      let a := corrected ((raw p)⁻¹ j) u v (f.coeff 0) (g.coeff 0)
      a ≠ 0 ∧ ‖a‖ ≤ 16*(M:ℝ)^2 ∧ (observed p a).rank ≤ 2 := by
  have hu := raw_invertible hn p hs (h.polar.trans_lt (by linarith))
  obtain ⟨f,g,u,v,hdata,hfg,hf,hg,ha,hq,hc⟩ := gate_equations p hs hu j
  let a := corrected ((raw p)⁻¹ j) u v (f.coeff 0) (g.coeff 0)
  obtain ⟨hr,hij⟩ := observe_rank p a f g hq
  have he (w i j) := (observed_error hn p w i j).trans (mul_le_mul_of_nonneg_right
    h.polar (norm_nonneg w))
  obtain ⟨hl,hr'⟩ := slopes_nonzero (by omega : 0 < n) a ha (slopes n f) (slopes n g)
    (show δ < 1 by linarith) (fun i j => by rw [← hij]; exact he a i j)
  obtain ⟨hb,hu',hv'⟩ := residual_bound (by omega : 0 < n) _ _ a u v _ hl hr' hd hd' he hij
    (fun i j k => by
      rw [← measured_term,← measured_term,← map_add,← hc]
      exact h.cubic _ _ _ _)
  obtain ⟨lf,cf,bu⟩ := absorb_operand hs hm h hd hd' ht f u hf hu'
  obtain ⟨lg,cg,bv⟩ := absorb_operand hs hm h hd hd' ht g v hg hv'
  exact ⟨f,g,u,v,hdata,hfg,hf,hg,lf,lg,cf,cg,bu,bv,ha,by
    linarith only [hb,mul_le_mul lf lg hr'.le (by positivity)],hr⟩

theorem inverse_last (n : ℕ) (hn : 2 ≤ n) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ), slotHeight p ≤ M → 1 ≤ M →
    ∀ δ : ℝ, Measurements p δ → 0 ≤ δ → n*δ*M ≤ η → ∀ j,
      ‖(raw p)⁻¹ j ⟨n-1,by omega⟩‖ ≤ C*(M:ℝ)^2*δ^((n-1 : ℝ)/n) := by
  obtain ⟨K,d,hK,hd,_,hh⟩ := truncatedHankel_last_weight n hn
  refine ⟨16*K+512,min d (1/256),by positivity,by positivity,
    (min_le_right _ _).trans (by norm_num),?_⟩
  intro p M hs hm δ h hδ ht j
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have he : δ ≤ n*δ*M := by
    calc
      _ ≤ (n:ℝ)*δ := le_mul_of_one_le_left hδ (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hm'
  have hd' := (he.trans ht).trans (min_le_left _ _)
  have ht' := ht.trans (min_le_right _ _)
  obtain ⟨f,g,u,v,_,_,_,_,_,_,hf,hg,hu,hv,ha,hb,hr⟩ :=
    gate_rigidity hn hs hm h hδ (by linarith) ht' j
  let a := corrected ((raw p)⁻¹ j) u v (f.coeff 0) (g.coeff 0)
  let z := (‖a‖ : ℂ)⁻¹
  have hz : ‖z‖ = ‖a‖⁻¹ := by simp [z]
  have hnz : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hw : ‖z • a‖ = 1 := by rw [norm_smul,hz,inv_mul_cancel₀ hnz.ne']
  have hw' : observed p (z • a) = z • observed p a := by
    simp only [observed,part,combination,Pi.smul_apply,smul_eq_mul,mul_smul,
      ← Finset.smul_sum,map_smul,Matrix.submatrix_smul]
  have hr' : (observed p (z • a)).rank ≤ 2 := by
    rw [hw',Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (inv_ne_zero (by exact_mod_cast hnz.ne')))]
    exact hr
  let l : Fin n := ⟨n-1,by omega⟩
  let θ := (n-1 : ℝ)/n
  have hx := hh _ _ δ hδ hd' hw hr' (fun i k => by
    apply (observed_error hn p _ i k).trans
    rw [hw,mul_one]
    exact h.polar)
  change ‖z*a l‖ ≤ K*δ^θ at hx
  rw [norm_mul,hz,← div_eq_inv_mul,div_le_iff₀ hnz] at hx
  have hz' : δ ≤ δ^θ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hδ (by linarith : δ ≤ 1)
      (show 0 ≤ θ from div_nonneg (by linarith) (by positivity))
      (show θ ≤ 1 from (div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  have hc (c : ℂ) (w : Fin n → ℂ) (hc : ‖c‖ ≤ 2*M) (hw : ‖w‖ ≤ 128*δ*M) :
      ‖c*w l‖ ≤ 256*(M:ℝ)^2*δ^θ := by
    rw [norm_mul]
    apply (mul_le_mul hc ((norm_le_pi_norm _ _).trans hw) (norm_nonneg _) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left hz' (sq_nonneg (M:ℝ))]
  have heq : (raw p)⁻¹ j l = a l + f.coeff 0*v l + g.coeff 0*u l := by
    simp only [a,corrected,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change ‖(raw p)⁻¹ j l‖ ≤ _
  rw [heq]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hx (hc _ _ hf hv))) (hc _ _ hg hu)).trans
  linarith only [mul_le_mul_of_nonneg_left (show ‖a‖ ≤ 16*(M:ℝ)^2 from hb)
    (show 0 ≤ K*δ^θ by positivity)]

theorem truncated_sharp_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ),
      1 ≤ M → slotHeight p ≤ M → 1 ≤ C*(M:ℝ)^3*(err p)^((n-1 : ℝ)/n) := by
  obtain ⟨K,hK,h⟩ := measurement_cost n hn
  obtain ⟨C,η,hC,hη,hη',hb⟩ := inverse_last n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hk : 0 < K := by linarith
  let θ := (n-1 : ℝ)/n
  have hθ : 0 ≤ θ := div_nonneg (by linarith) hn0.le
  let B := max (n*C*K^θ) (n*K/η)
  have h1 : 1 ≤ B := le_trans ((le_div_iff₀ hη).mpr (by nlinarith)) (le_max_right _ _)
  refine ⟨B,by linarith,fun p M hm hs => ?_⟩
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have he : 0 ≤ err p := dist_nonneg
  have hm3 : (M:ℝ) ≤ (M:ℝ)^3 := le_self_pow₀ hm' (by decide)
  have hme : 0 ≤ (M:ℝ) := by positivity
  let δ := K*err p
  have hd : 0 ≤ δ := mul_nonneg hk.le he
  by_cases ht : n*δ*M ≤ η
  · have hd' : δ < 1 := by
      have h2 := mul_le_mul_of_nonneg_right hn' hd
      linarith [le_mul_of_one_le_right (show 0 ≤ (n:ℝ)*δ by positivity) hm']
    have hu := raw_invertible hn p hs ((h p).polar.trans_lt hd')
    let l : Fin n := ⟨n-1,by omega⟩
    have hv : ∑ j, raw p l j * (raw p)⁻¹ j l = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv (raw p) hu) l) l
    calc
      1 = ‖∑ j, raw p l j * (raw p)⁻¹ j l‖ := by rw [hv,norm_one]
      _ ≤ ∑ j, ‖raw p l j * (raw p)⁻¹ j l‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (M:ℝ)*(C*(M:ℝ)^2*δ^θ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul ((slotHeight_le_iff p M).mp hs (.inr (l,registerSlot j)))
          (hb p M hs hm δ (h p) hd ht j) (norm_nonneg _) hme
      _ = n*C*K^θ*(M:ℝ)^3*(err p)^θ := by
        simp [δ,Real.mul_rpow hk.le he]
        ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · by_cases he' : err p ≤ 1
    · have hx : err p ≤ (err p)^θ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' he he' hθ
          (show θ ≤ 1 from (div_le_one hn0).mpr (by linarith))
      calc
        1 ≤ n*K/η*(M:ℝ)*err p := by
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hη]
          unfold δ at ht
          linarith
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1
        (one_le_pow₀ hm')) (Real.one_le_rpow (by linarith) hθ)

theorem truncated_error_sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M →
      let α := -(3*(n:ℝ)/(n-1 : ℝ))
      let E := boundedSlotError M (encodeTensor n (truncatedTensor n))
      c*(M:ℝ)^α ≤ E ∧ E ≤ (M:ℝ)^α := by
  obtain ⟨C,hC,h⟩ := truncated_sharp_lower n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  let β := (n:ℝ)/(n-1 : ℝ)
  have hb : 0 < β := div_pos hnp hp
  let α := -(3*(n:ℝ)/(n-1 : ℝ))
  have ha : α < 0 := neg_neg_of_pos (div_pos (by positivity) hp)
  refine ⟨C^(-β),by positivity,fun M hm => ?_⟩
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : 0 < (M:ℝ) := by linarith
  constructor
  · obtain ⟨p,hs,he⟩ := boundedSlotError_attained M (encodeTensor n (truncatedTensor n))
    rw [he]
    change C^(-β)*(M:ℝ)^α ≤ err p
    have hx := (div_le_iff₀' (show 0 < C*(M:ℝ)^3 by positivity)).mpr (h p M hm hs)
    have hy := Real.rpow_le_rpow (by positivity) hx hb.le
    have hz : 0 ≤ err p := dist_nonneg
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,one_div,
      Real.mul_rpow hC.le (by positivity),← Real.rpow_mul hz,
      show ((n-1 : ℝ)/n)*β = 1 by unfold β; field_simp,
      Real.rpow_one,← Real.rpow_natCast_mul hm0.le] at hy
    rw [Real.rpow_neg hC.le,show α = -((↑(3:ℕ) : ℝ)*β) by unfold α β; push_cast; ring,
      Real.rpow_neg hm0.le]
    simpa [mul_comm] using hy
  · have he : (M:ℝ)^α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm' ha.le
    obtain ⟨p,_,hs,hp',_⟩ := truncated_parallel_height_upper n hn ((M:ℝ)^α) (by positivity) he
    apply (boundedSlotError_le_iff _ _ _).mpr
    refine ⟨p,hs.trans ?_,hp'⟩
    apply Nat.ceil_le.mpr
    rw [← Real.rpow_mul hm0.le,
      show α * -((n-1 : ℝ)/(3*n)) = 1 by unfold α; field_simp,Real.rpow_one]

theorem truncated_height_sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let s := -((n-1 : ℝ)/(3*n))
      (∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ),
        1 ≤ M → slotHeight p ≤ M → err p ≤ ε → c*ε^s ≤ M) ∧
      ∃ p : TupleProgram (n+n) n (Fin n), IsParallel p ∧
        slotHeight p ≤ ⌈ε^s⌉₊ ∧ err p ≤ ε ∧ (⌈ε^s⌉₊ : ℝ) < ε^s+1 := by
  obtain ⟨C,hC,h⟩ := truncated_sharp_lower n hn
  refine ⟨C^(-(1/3:ℝ)),by positivity,fun ε he he' =>
    ⟨fun p M hm hs hp => ?_,truncated_parallel_height_upper n hn ε he he'⟩⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx := (h p M hm hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (show 0 ≤ err p from dist_nonneg) hp
      (show 0 ≤ (n-1 : ℝ)/n from div_nonneg (by linarith) (by positivity))) (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,← Real.rpow_mul_natCast hC.le,← Real.rpow_mul_natCast he.le,
    show -(1/3:ℝ)*(↑(3:ℕ) : ℝ) = -1 by norm_num,
    show -((n-1 : ℝ)/(3*n))*(↑(3:ℕ) : ℝ) = -((n-1 : ℝ)/n) by push_cast; ring,
    Real.rpow_neg hC.le,Real.rpow_one,Real.rpow_neg he.le,← mul_inv,
    inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

end
end Incidence.BilinearTensor
