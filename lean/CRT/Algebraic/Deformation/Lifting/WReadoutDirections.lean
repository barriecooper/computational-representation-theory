module

public import CRT.Algebraic.Deformation.Lifting.FullWResources

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

noncomputable section

/-- A rank-two direction in an approximately full W pencil must point toward
the second target. The bound is invariant under rescaling the direction. -/
theorem fullW_direction_squared (F G D : Matrix (Fin 4) (Fin 4) ℂ) (a b : ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hs : ε ≤ 1/64)
    (hF : ∀ u v, ‖quadraticPolarization (targetW 0) u v - F u v‖ ≤ 2*ε)
    (hG : ∀ u v, ‖quadraticPolarization (targetW 1) u v - G u v‖ ≤ 2*ε)
    (he : D = a • F + b • G) (hr : D.rank ≤ 2) :
    ‖a‖^2 ≤ 32*ε*‖b‖^2 := by
  let w : Fin 2 → ℂ := ![a,b]
  have hd : D.det = 0 := by
    by_contra hn
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hr
    omega
  have hlin (u v : Fin 4) : quadraticPolarization (∑ i, w i • targetW i) u v =
      a * quadraticPolarization (targetW 0) u v +
        b * quadraticPolarization (targetW 1) u v := by
    unfold quadraticPolarization
    simp [Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,w]
  have hnear (u v : Fin 4) : ‖quadraticPolarization (∑ i, w i • targetW i) u v - D u v‖ ≤
      2*ε*(‖a‖+‖b‖) := by
    rw [hlin,he,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
    change ‖a * _ + b * _ - (a * F u v + b * G u v)‖ ≤ _
    rw [show a * quadraticPolarization (targetW 0) u v + b * quadraticPolarization (targetW 1) u v -
      (a * F u v + b * G u v) =
        a * (quadraticPolarization (targetW 0) u v - F u v) +
        b * (quadraticPolarization (targetW 1) u v - G u v) by ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖a‖*(2*ε)+‖b‖*(2*ε) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hF u v) (norm_nonneg a))
          (mul_le_mul_of_nonneg_left (hG u v) (norm_nonneg b))
      _ = _ := by ring
  have hh := fullW_pencil_kernel_stability w D _ (by positivity) hd hnear
  change ‖a‖^2 ≤ 4*(‖a‖+‖b‖)*(2*ε*(‖a‖+‖b‖)) at hh
  have hm : ‖a‖^2 ≤ 16*ε*(‖a‖^2+‖b‖^2) := by
    calc
      _ ≤ 8*ε*(‖a‖+‖b‖)^2 := hh.trans_eq (by ring)
      _ ≤ 16*ε*(‖a‖^2+‖b‖^2) := by
        have hdiff := mul_nonneg (show 0 ≤ 8*ε by positivity) (sq_nonneg (‖a‖-‖b‖))
        nlinarith only [hdiff]
  have hc := mul_le_mul_of_nonneg_right (show 16*ε ≤ 1/2 by linarith) (sq_nonneg ‖a‖)
  nlinarith only [hm,hc]


private theorem targetW_entry_03_02 :
    quadraticPolarization (targetW 0) 0 3 = 1 ∧
    quadraticPolarization (targetW 0) 0 2 = 0 ∧
    quadraticPolarization (targetW 1) 0 3 = 0 ∧
    quadraticPolarization (targetW 1) 0 2 = 1 := by
  have h0 := fullW_pencil_matrix (![1,0] : Fin 2 → ℂ)
  have h1 := fullW_pencil_matrix (![0,1] : Fin 2 → ℂ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, one_smul, add_zero, zero_add] at h0 h1
  rw [h0,h1]
  norm_num

private theorem W_mixed_column_error
    (F G : Matrix (Fin 4) (Fin 4) ℂ) (a b : ℂ) (ε : ℝ)
    (hF : ∀ u v, ‖quadraticPolarization (targetW 0) u v - F u v‖ ≤ 2*ε)
    (hG : ∀ u v, ‖quadraticPolarization (targetW 1) u v - G u v‖ ≤ 2*ε) :
    ‖a-(a*F 0 3+b*G 0 3)‖ ≤ (‖a‖+‖b‖)*(2*ε) ∧
    ‖b-(a*F 0 2+b*G 0 2)‖ ≤ (‖a‖+‖b‖)*(2*ε) := by
  have hb (u v : Fin 4) : ‖a*(quadraticPolarization (targetW 0) u v-F u v) +
      b*(quadraticPolarization (targetW 1) u v-G u v)‖ ≤ (‖a‖+‖b‖)*(2*ε) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hF u v) (norm_nonneg a))
      (mul_le_mul_of_nonneg_left (hG u v) (norm_nonneg b))
  obtain ⟨h03,h02,h13,h12⟩ := targetW_entry_03_02
  constructor
  · convert hb 0 3 using 2
    rw [h03,h13]
    ring
  · convert hb 0 2 using 2
    rw [h02,h12]
    ring

private theorem W_output_pencil_independent
    (F G : Matrix (Fin 4) (Fin 4) ℂ) (a b : ℂ) (ε : ℝ) (_hε : 0 ≤ ε) (hs : ε ≤ 1/64)
    (hF : ∀ u v, ‖quadraticPolarization (targetW 0) u v - F u v‖ ≤ 2*ε)
    (hG : ∀ u v, ‖quadraticPolarization (targetW 1) u v - G u v‖ ≤ 2*ε)
    (h : a • F + b • G = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1,h2⟩ := W_mixed_column_error F G a b ε hF hG
  have hz (u v : Fin 4) : a*F u v + b*G u v = 0 :=
    congrFun (congrFun h u) v
  rw [hz,sub_zero] at h1 h2
  have hb := mul_le_mul_of_nonneg_left (show 2*ε ≤ 1/32 by linarith)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))
  have hza : ‖a‖ = 0 := by linarith [norm_nonneg a,norm_nonneg b]
  have hzb : ‖b‖ = 0 := by linarith [norm_nonneg a,norm_nonneg b]
  exact ⟨norm_eq_zero.mp hza,norm_eq_zero.mp hzb⟩

private theorem W_readout_minor_lower (F G P : Matrix (Fin 4) (Fin 4) ℂ)
    (a b d : ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hs : ε ≤ 1/64)
    (hF : ∀ u v, ‖quadraticPolarization (targetW 0) u v - F u v‖ ≤ 2*ε)
    (hG : ∀ u v, ‖quadraticPolarization (targetW 1) u v - G u v‖ ≤ 2*ε)
    (he : d • P = a • F + b • G) (hr : P.rank ≤ 2) :
    ‖a‖^2 ≤ 32*ε*‖b‖^2 ∧ ‖b‖ ≤ 2*(‖d‖*‖P 0 2‖) := by
  have hr' : (d • P).rank ≤ 2 := by
    by_cases hd : d = 0
    · simp [hd]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd)]
      exact hr
  have hh := fullW_direction_squared F G _ a b ε hε hs hF hG he hr'
  have hle : ‖a‖ ≤ ‖b‖ := by
    have hb := mul_le_mul_of_nonneg_right (show 32*ε ≤ 1 by linarith) (sq_nonneg ‖b‖)
    nlinarith only [hh,hb,norm_nonneg a,norm_nonneg b]
  have hz : a * F 0 2+b * G 0 2 = d * P 0 2 :=
    (congrFun (congrFun he 0) 2).symm
  have hc := (W_mixed_column_error F G a b ε hF hG).2
  rw [hz] at hc
  have hn := norm_sub_le b (b-d*P 0 2)
  rw [sub_sub_cancel,norm_mul] at hn
  have hE : (‖a‖+‖b‖)*(2*ε) ≤ ‖b‖/2 := by
    calc
      _ ≤ (‖b‖+‖b‖)*(2*ε) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg (norm_nonneg b) (show 0 ≤ 1/2-4*ε by linarith)]
  have hh' := norm_sub_le (d*P 0 2) (d*P 0 2-b)
  rw [sub_sub_cancel,norm_mul,norm_sub_rev] at hh'
  exact ⟨hh,by linarith only [hc,hE,hh']⟩

/-- The two actual pencil directions force quantitative inequalities on the
newest raw weight and on the determinant. The determinant is nonzero in
the small-error regime. -/
theorem fullW_readout_direction_bounds (F G A B : Matrix (Fin 4) (Fin 4) ℂ)
    (a b e f : ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hs : ε ≤ 1/64)
    (hF : ∀ u v, ‖quadraticPolarization (targetW 0) u v - F u v‖ ≤ 2*ε)
    (hG : ∀ u v, ‖quadraticPolarization (targetW 1) u v - G u v‖ ≤ 2*ε)
    (h₁ : F = a • A + b • B) (h₂ : G = e • A + f • B)
    (hA : A.rank ≤ 2) (hB : B.rank ≤ 2) :
    let d := a*f-b*e
    d ≠ 0 ∧ 1 ≤ 512*ε*(‖b‖*‖B 0 2‖)^2 ∧
      1 ≤ 2048*ε*(‖d‖*‖A 0 2‖*‖B 0 2‖)^2 ∧
      (∀ i, ‖B i i‖ ≤ (1/8 : ℝ)*‖B 0 2‖) := by
  let d := a*f-b*e
  have ha : d • A = f • F + (-b) • G := by
    rw [h₁,h₂]
    ext u v
    simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, d]
    ring
  have hb : d • B = (-e) • F + a • G := by
    rw [h₁,h₂]
    ext u v
    simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, d]
    ring
  have hd : d ≠ 0 := by
    intro hz
    have ha' : f • F + (-b) • G = 0 := by rw [← ha,hz,zero_smul]
    have hb' : (-e) • F + a • G = 0 := by rw [← hb,hz,zero_smul]
    obtain ⟨hf,hb₀⟩ := W_output_pencil_independent F G f (-b) ε hε hs hF hG ha'
    obtain ⟨he,ha₀⟩ := W_output_pencil_independent F G (-e) a ε hε hs hF hG hb'
    have hG0 : G = 0 := by simp [h₂,neg_eq_zero.mp he,hf]
    have hn := hG 0 2
    rw [targetW_second_entry,hG0] at hn
    simp at hn
    linarith
  obtain ⟨hf,hb₀⟩ := W_readout_minor_lower F G A f (-b) d ε hε hs hF hG ha hA
  obtain ⟨he,ha₀⟩ := W_readout_minor_lower F G B (-e) a d ε hε hs hF hG hb hB
  rw [norm_neg] at hf hb₀ he
  have hdet : ‖d‖^2 ≤ 128*ε*(‖a‖*‖b‖)^2 := by
    have hnorm : ‖d‖ ≤ ‖a‖*‖f‖+‖b‖*‖e‖ := by
      simpa [d,norm_mul] using norm_sub_le (a*f) (b*e)
    calc
      _ ≤ (‖a‖*‖f‖+‖b‖*‖e‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ ≤ 2*(‖a‖^2*‖f‖^2 + ‖b‖^2*‖e‖^2) := by
        nlinarith only [sq_nonneg (‖a‖*‖f‖-‖b‖*‖e‖)]
      _ ≤ 2*(‖a‖^2*(32*ε*‖b‖^2)+‖b‖^2*(32*ε*‖a‖^2)) := by gcongr
      _ = _ := by ring
  have hp : 0 < ‖d‖^2 := by exact pow_pos (norm_pos_iff.mpr hd) _
  have hfirst : ‖d‖^2 ≤ ‖d‖^2 * (512*ε*(‖b‖*‖B 0 2‖)^2) := by
    calc
      _ ≤ _ := hdet
      _ ≤ 128*ε*((2*(‖d‖*‖B 0 2‖))*‖b‖)^2 := by gcongr
      _ = _ := by ring
  have hsecond : ‖d‖^2 ≤ ‖d‖^2 * (2048*ε*(‖d‖*‖A 0 2‖*‖B 0 2‖)^2) := by
    calc
      _ ≤ _ := hdet
      _ ≤ 128*ε*((2*(‖d‖*‖B 0 2‖))*(2*(‖d‖*‖A 0 2‖)))^2 := by gcongr
      _ = _ := by ring
  have hdiag (i : Fin 4) : ‖B i i‖ ≤ (1/8 : ℝ)*‖B 0 2‖ := by
    have htarget (j : Fin 2) : quadraticPolarization (targetW j) i i = 0 := by
      have h0 := fullW_pencil_matrix (![1,0] : Fin 2 → ℂ)
      have h1 := fullW_pencil_matrix (![0,1] : Fin 2 → ℂ)
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        one_smul,zero_smul,zero_add,add_zero] at h0 h1
      fin_cases j
      · change quadraticPolarization (targetW 0) i i = 0
        rw [h0]
        fin_cases i <;> rfl
      · change quadraticPolarization (targetW 1) i i = 0
        rw [h1]
        fin_cases i <;> rfl
    have hF' := hF i i
    have hG' := hG i i
    rw [htarget 0,zero_sub,norm_neg] at hF'
    rw [htarget 1,zero_sub,norm_neg] at hG'
    have hel : ‖e‖ ≤ ‖a‖ := by
      have hc := mul_le_mul_of_nonneg_right (show 32*ε ≤ 1 by linarith) (sq_nonneg ‖a‖)
      nlinarith only [he,hc,norm_nonneg a,norm_nonneg e]
    have hB' : ‖d‖*‖B i i‖ ≤ 4*ε*‖a‖ := by
      have hh : d * B i i = -e*F i i+a*G i i := congrFun (congrFun hb i) i
      rw [← norm_mul,hh]
      calc
        _ ≤ ‖-e*F i i‖ + ‖a*G i i‖ := norm_add_le _ _
        _ ≤ ‖a‖*(2*ε)+‖a‖*(2*ε) := by
          rw [norm_mul,norm_neg,norm_mul]
          gcongr
        _ = _ := by ring
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hd)
    calc
      _ ≤ _ := hB'
      _ ≤ 4*ε*(2*(‖d‖*‖B 0 2‖)) := by gcongr
      _ ≤ (1/8 : ℝ)*(‖d‖*‖B 0 2‖) := by
        rw [show 4*ε*(2*(‖d‖*‖B 0 2‖)) = (8*ε)*(‖d‖*‖B 0 2‖) by ring]
        gcongr
        linarith
      _ = _ := by ring
  exact ⟨hd,le_of_mul_le_mul_left (by simpa using hfirst) hp,
    le_of_mul_le_mul_left (by simpa using hsecond) hp,hdiag⟩


/-- The determinant and newest raw weight bounds for two actual pushes. -/
theorem fullW_actual_readout_direction_bounds (l r : AffineForm 4 0) (u v : AffineForm 4 1)
    (g : Fin 2 → AffineForm 4 2)
    (hs : dist (BilinearTensor.encodeTensor 2 BilinearTensor.W)
      (coordinates (⟨(Program.empty.push l r).push u v,g⟩ : TupleProgram 4 2 (Fin 2))) ≤ 1/64) :
    let p := Program.empty.push l r
    let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
    let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
    let A := quadraticPolarization (quadraticGenerators q.program 1)
    let B := quadraticPolarization (quadraticGenerators q.program 0)
    let b := g 0 (registerSlot 0)
    let d := g 0 (registerSlot 1)*g 1 (registerSlot 0) - b*g 1 (registerSlot 1)
    d ≠ 0 ∧ 1 ≤ 512*ε*(‖b‖*‖B 0 2‖)^2 ∧
      1 ≤ 2048*ε*(‖d‖*‖A 0 2‖*‖B 0 2‖)^2 ∧
      (∀ i, ‖B i i‖ ≤ (1/8 : ℝ)*‖B 0 2‖) := by
  let p := Program.empty.push l r
  let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
  let G (j : Fin 2) := quadraticPolarization (quadraticGenerators q.program j)
  let μ := (u.eval p.registers).coeff 0 * v (registerSlot 0) +
    u (registerSlot 0) * (v.eval p.registers).coeff 0
  let a (i : Fin 2) := g i (registerSlot 1) + g i (registerSlot 0)*μ
  let b (i : Fin 2) := g i (registerSlot 0)
  have he (i : Fin 2) : quadraticPolarization (q.output i) =
      a i • G 1 + b i • G 0 := by
    have hq := twoProduct_quadratic_weights l r u v g i
    have hhom (j : Fin 2) : (quadraticGenerators q.program j).IsHomogeneous 2 := by
      obtain ⟨L,R,hL,hR,he⟩ := quadraticGenerators_factor q.program j
      rw [he]
      exact hL.mul hR
    change homogeneousComponent 2 (q.output i) =
      C (b i) * quadraticGenerators q.program 0 + C (a i) * quadraticGenerators q.program 1 at hq
    change polarization (homogeneousComponent 2 (q.output i)) = _
    rw [hq,map_add,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul]
    simp only [G,quadraticPolarization,homogeneousComponent_eq_self (hhom _)]
    abel
  have hh := fullW_readout_direction_bounds _ _ _ _ (a 0) (b 0) (a 1) (b 1) ε
    dist_nonneg hs (fullW_polarization_error q 0) (fullW_polarization_error q 1)
    (he 0) (he 1) (one_generator_rank q.program 1) (one_generator_rank q.program 0)
  dsimp only at hh ⊢
  change _ ∧ 1 ≤ 512*ε*(‖b 0‖*‖G 0 0 2‖)^2 ∧ 1 ≤
    2048*ε*(‖g 0 (registerSlot 1)*g 1 (registerSlot 0)-b 0*g 1 (registerSlot 1)‖*
      ‖G 1 0 2‖*‖G 0 0 2‖)^2 ∧ (∀ i, ‖G 0 i i‖ ≤ (1/8 : ℝ)*‖G 0 0 2‖)
  have hdet : a 0*b 1-b 0*a 1 = g 0 (registerSlot 1)*g 1 (registerSlot 0)-b 0*g 1 (registerSlot 1) := by
    dsimp [a,b]
    ring
  rwa [hdet] at hh

/-- The sharp lower exponent holds for a sequential witness whenever the
linear parts of the newest operands stay within a linear slot-height bound. -/
theorem fullW_unamplified_witness_error_lower (l r : AffineForm 4 0) (u v : AffineForm 4 1)
    (g : Fin 2 → AffineForm 4 2) (M : ℕ) (hM : 1 ≤ M) (K : ℝ) (hK : 1 ≤ K)
    (h : slotHeight (⟨(Program.empty.push l r).push u v,g⟩ : TupleProgram 4 2 (Fin 2)) ≤ M)
    (hlin : ∀ i : Fin 4,
      let p := Program.empty.push l r
      ‖eval (Pi.single i 1) (homogeneousComponent 1 (u.eval p.registers))‖ ≤ K*M ∧
      ‖eval (Pi.single i 1) (homogeneousComponent 1 (v.eval p.registers))‖ ≤ K*M) :
    1 / (2048*K^4*(M : ℝ)^6) ≤ dist (BilinearTensor.encodeTensor 2 BilinearTensor.W)
      (coordinates (⟨(Program.empty.push l r).push u v,g⟩ : TupleProgram 4 2 (Fin 2))) := by
  let p := Program.empty.push l r
  let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
  have hε : 0 ≤ ε := dist_nonneg
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  change _ ≤ ε
  by_cases hs : ε ≤ 1/64
  · have hw := (fullW_actual_readout_direction_bounds l r u v g hs).2.1
    let B := quadraticPolarization (quadraticGenerators q.program 0)
    change 1 ≤ 512*ε*(‖g 0 (registerSlot 0)‖*‖B 0 2‖)^2 at hw
    have hb : ‖g 0 (registerSlot 0)‖ ≤ (M : ℝ) :=
      (slotHeight_le_iff q M).1 h (.inr (0,registerSlot 0))
    have hB : ‖B 0 2‖ ≤ 2*(K*(M : ℝ))^2 := by
      let U := homogeneousComponent 1 (u.eval p.registers)
      let V := homogeneousComponent 1 (v.eval p.registers)
      have hU : U.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
      have hV : V.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
      change ‖quadraticPolarization (U*V) 0 2‖ ≤ _
      rw [quadraticPolarization,homogeneousComponent_eq_self (hU.mul hV),
        polarization_mul_linear hU hV,pow_two]
      exact norm_two_products (hlin 0).1 (hlin 2).2 (hlin 0).2 (hlin 2).1
    rw [div_le_iff₀ (by positivity)]
    calc
      1 ≤ _ := hw
      _ ≤ 512*ε*((M : ℝ)*(2*(K*(M : ℝ))^2))^2 := by gcongr
      _ = ε*(2048*K^4*(M : ℝ)^6) := by ring
  · have hL : 1 ≤ K^4 * (M : ℝ)^6 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hm)
    exact (one_div_le_one_div_of_le (by norm_num) (show 64 ≤ 2048*K^4*(M : ℝ)^6 by
      linarith only [show 64 ≤ 2048*(K^4*(M : ℝ)^6) by linarith, mul_assoc (2048:ℝ) (K^4) ((M:ℝ)^6)])).trans
      (le_of_lt (lt_of_not_ge hs))

end

end Incidence.ProductWitnessTangent
