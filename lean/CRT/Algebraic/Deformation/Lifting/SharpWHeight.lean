module

public import CRT.Algebraic.Deformation.Lifting.WReadoutDirections
public import CRT.Algebraic.Deformation.Lifting.CoefficientProductBounds

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

noncomputable section

private theorem norm_eval_unit_le_box (P : Polynomials 4) (hP : P.totalDegree ≤ 4)
    (i : Fin 4) :
    ‖eval (Pi.single i 1) P‖ ≤ (625 : ℝ)*‖coefficientsInBox (ambient := 2) P‖ := by
  classical
  let x := coefficientsInBox (ambient := 2) P
  have hboxes (d : P.support) : ∃ e : DegreeBox 4 2, boxExponent e = d.val :=
    supported_in_box (t := 2) hP (mem_support_iff.mp d.property)
  choose boxes hboxes using hboxes
  have hcard : P.support.card ≤ 625 := by
    have hi : Function.Injective boxes := by
      intro a b hab
      apply Subtype.ext
      rw [← hboxes a,← hboxes b,hab]
    have hh := Fintype.card_le_of_injective boxes hi
    rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  rw [eval_eq]
  calc
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d * ∏ j ∈ d.support, (Pi.single i (1 : ℂ) : Fin 4 → ℂ) j ^ d j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ P.support, ‖x‖ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      have he : ‖∏ j ∈ d.support, (Pi.single i (1 : ℂ) : Fin 4 → ℂ) j ^ d j‖ ≤ 1 := by
        rw [norm_prod]
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro j _
        rw [norm_pow]
        apply pow_le_one₀ (norm_nonneg _)
        by_cases hji : j = i <;> simp [hji]
      apply (mul_le_of_le_one_right (norm_nonneg _) he).trans
      let e := boxes ⟨d,hd⟩
      have hE : boxExponent e = d := hboxes ⟨d,hd⟩
      rw [← hE]
      exact norm_le_pi_norm x e
    _ = (P.support.card : ℝ)*‖x‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)

/-- One off-diagonal W pivot quantitatively separates the two linear
factors when both associated diagonal coefficients are small. -/
theorem W_factor_wedge_bound (u v : Fin 4 → ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : ∀ i j, B i j = u i*v j+v i*u j)
    (hd : ∀ i, ‖B i i‖ ≤ (1/8 : ℝ)*‖B 0 2‖) :
    ‖B 0 2‖/2 ≤ ‖u 0*v 2-v 0*u 2‖ := by
  have he : (B 0 2)^2 = (u 0*v 2-v 0*u 2)^2 + B 0 0*B 2 2 := by
    rw [hB 0 2,hB 0 0,hB 2 2]
    ring
  have hh := norm_add_le ((u 0*v 2-v 0*u 2)^2) (B 0 0*B 2 2)
  rw [← he,norm_pow,norm_pow,norm_mul] at hh
  have hb := mul_le_mul (hd 0) (hd 2) (norm_nonneg _) (by positivity)
  nlinarith only [hh,hb,norm_nonneg (B 0 2),norm_nonneg (u 0*v 2-v 0*u 2)]

private theorem amplified_factor_combination (u v : Fin 4 → ℂ) (c d : ℂ) (B02 M : ℝ)
    (hM : 0 < M) (hw : B02/2 ≤ ‖u 0*v 2-v 0*u 2‖)
    (hc : ‖u‖ ≤ M+‖c‖*(2*M^2)) (hu : 2*M < ‖u‖) :
    B02 ≤ 16*M^2*‖c • v+d • u‖ := by
  let w := c • v+d • u
  have hU : 0 < ‖u‖ := by linarith
  have hcoef : ‖u‖ ≤ 4*M^2*‖c‖ := by nlinarith only [hc,hu]
  have hdet : c*(u 0*v 2-v 0*u 2) = u 0*w 2-w 0*u 2 := by
    simp [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hb : ‖c‖*(B02/2) ≤ 2*‖u‖*‖w‖ := by
    calc
      _ ≤ ‖c‖*‖u 0*v 2-v 0*u 2‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ = ‖u 0*w 2-w 0*u 2‖ := by rw [← norm_mul,hdet]
      _ ≤ ‖u 0*w 2‖+‖w 0*u 2‖ := norm_sub_le _ _
      _ ≤ ‖u‖*‖w‖+‖w‖*‖u‖ := by
        rw [norm_mul,norm_mul]
        gcongr <;> apply norm_le_pi_norm
      _ = _ := by ring
  have hcn : 0 < ‖c‖ := by
    by_contra! hh
    have hz : ‖c‖ = 0 := le_antisymm hh (norm_nonneg _)
    rw [hz,mul_zero] at hcoef
    linarith
  have hh : ‖c‖*(B02/2) ≤ ‖c‖*(8*M^2*‖w‖) := by
    calc
      _ ≤ _ := hb
      _ ≤ 2*(4*M^2*‖c‖)*‖w‖ := by gcongr
      _ = _ := by ring
  have := le_of_mul_le_mul_left hh hcn
  linarith

private theorem cubic_coefficient_norm_le (p : TupleProgram 4 2 (Fin 2)) (i : Fin 2) :
    ‖coefficientsInBox (ambient := 5) (homogeneousComponent 3 (p.output i))‖ ≤
      dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).2
  intro e
  change ‖(homogeneousComponent 3 (p.output i)).coeff (boxExponent e)‖ ≤ _
  rw [coeff_homogeneousComponent]
  split
  · rename_i he
    have hz : (targetW i).coeff (boxExponent e) = 0 := by
      by_contra hn
      have hs := le_totalDegree (mem_support_iff.mpr hn)
      have ht := (targetW_homogeneous i).totalDegree_le
      change (boxExponent e).degree ≤ _ at hs
      omega
    have hh := fullW_coefficient_error p i (boxExponent e)
    simpa [hz] using hh
  · simp

private theorem cubic_product_controls_pivot (κ : ℝ)
    (hκ : ∀ (x y : DegreeBox 4 2 → ℂ), κ*‖x‖*‖y‖ ≤
      ‖(boxProduct x y : DegreeBox 4 5 → ℂ)‖) (hκ₀ : 0 < κ)
    (A L : Polynomials 4) (hA : A.IsHomogeneous 2) (hL : L.IsHomogeneous 1) :
    κ * ‖quadraticPolarization A 0 2‖ * ‖(fun i => eval (Pi.single i 1) L : Fin 4 → ℂ)‖ ≤
      625 * ‖coefficientsInBox (ambient := 5) (A*L)‖ := by
  let x := coefficientsInBox (ambient := 2) A
  let y := coefficientsInBox (ambient := 2) L
  have hAd : A.totalDegree ≤ 4 := hA.totalDegree_le.trans (by decide)
  have hLd : L.totalDegree ≤ 4 := hL.totalDegree_le.trans (by decide)
  have ha : ‖quadraticPolarization A 0 2‖ ≤ ‖x‖ := by
    rw [quadraticPolarization_offDiagonal _ (by decide)]
    by_cases he : A.coeff (Finsupp.single 0 1+Finsupp.single 2 1) = 0
    · simp [he]
    · obtain ⟨e,he'⟩ := supported_in_box (t := 2) hAd he
      rw [← he']
      exact norm_le_pi_norm x e
  have hl : ‖(fun i => eval (Pi.single i 1) L : Fin 4 → ℂ)‖ ≤ 625*‖y‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => norm_eval_unit_le_box L hLd i
  have hh := hκ x y
  change κ*‖x‖*‖y‖ ≤ ‖coefficientsInBox (ambient := 5) (polynomialFromBox x*polynomialFromBox y)‖ at hh
  rw [show polynomialFromBox x = A from polynomialFromBox_coefficientsInBox hAd,
    show polynomialFromBox y = L from polynomialFromBox_coefficientsInBox hLd] at hh
  calc
    _ ≤ κ*‖x‖*(625*‖y‖) := by gcongr
    _ = 625*(κ*‖x‖*‖y‖) := by ring
    _ ≤ _ := by gcongr

private theorem cubics_of_amplified_operands (l r : AffineForm 4 0) (u v : AffineForm 4 1)
    (g : Fin 2 → AffineForm 4 2) (M : ℕ) (hM : 1 ≤ M) (κ : ℝ) (hκ₀ : 0 < κ)
    (hκ : ∀ (x y : DegreeBox 4 2 → ℂ), κ*‖x‖*‖y‖ ≤
      ‖(boxProduct x y : DegreeBox 4 5 → ℂ)‖)
    (h : slotHeight (⟨(Program.empty.push l r).push u v,g⟩ : TupleProgram 4 2 (Fin 2)) ≤ M)
    (hs : dist (BilinearTensor.encodeTensor 2 BilinearTensor.W)
      (coordinates (⟨(Program.empty.push l r).push u v,g⟩ : TupleProgram 4 2 (Fin 2))) ≤ 1/64)
    (hamp : let p := Program.empty.push l r
      ∃ i : Fin 4, 2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (u.eval p.registers))‖ ∨
        2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (v.eval p.registers))‖) :
    let p := Program.empty.push l r
    let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
    let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
    let A := quadraticPolarization (quadraticGenerators q.program 1)
    let B := quadraticPolarization (quadraticGenerators q.program 0)
    κ*(‖g 0 (registerSlot 0)‖*‖A 0 2‖*‖B 0 2‖) ≤ 10000*(M : ℝ)^2*ε := by
  let p := Program.empty.push l r
  let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
  let A := homogeneousComponent 2 (p.registers 0)
  let U := homogeneousComponent 1 (u.eval p.registers)
  let V := homogeneousComponent 1 (v.eval p.registers)
  let B := quadraticPolarization (U*V)
  let x (i : Fin 4) := eval (Pi.single i 1) U
  let y (i : Fin 4) := eval (Pi.single i 1) V
  let b := g 0 (registerSlot 0)
  let c := u (registerSlot 0)
  let d := v (registerSlot 0)
  let L := C c * V + C d * U
  have hX (j : Fin (1+(4+0))) : ‖l j‖ ≤ (M : ℝ) := by
    simpa only [q,p,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
      (slotHeight_le_iff q M).1 h (.inl ⟨(Fin.last 0).castSucc,false,j⟩)
  have hY (j : Fin (1+(4+0))) : ‖r j‖ ≤ (M : ℝ) := by
    simpa only [q,p,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
      (slotHeight_le_iff q M).1 h (.inl ⟨(Fin.last 0).castSucc,true,j⟩)
  have hu (j : Fin (1+(4+1))) : ‖u j‖ ≤ (M : ℝ) := by
    simpa only [q,p,slotValue,operands,Fin.lastCases_last] using
      (slotHeight_le_iff q M).1 h (.inl ⟨Fin.last 1,false,j⟩)
  have hv (j : Fin (1+(4+1))) : ‖v j‖ ≤ (M : ℝ) := by
    simpa only [q,p,slotValue,operands,Fin.lastCases_last] using
      (slotHeight_le_iff q M).1 h (.inl ⟨Fin.last 1,true,j⟩)
  have hR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hfirst (i : Fin 4) :
      ‖eval (Pi.single i 1) (homogeneousComponent 1 (p.registers 0))‖ ≤ 2*(M : ℝ)^2 := by
    change ‖eval (Pi.single i 1) (homogeneousComponent 1
      (l.eval Program.empty.registers * r.eval Program.empty.registers))‖ ≤ _
    rw [homogeneous_one_mul]
    simp only [homogeneousComponent_zero,map_add,map_mul,eval_C,affine_constant,
      affine_linear_at_unit,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simpa only [pow_two] using norm_two_products (hX _) (hY _) (hX _) (hY _)
  have hrise (f : AffineForm 4 1) (hf : ∀ j, ‖f j‖ ≤ (M : ℝ)) :
      ‖(fun i => eval (Pi.single i 1) (homogeneousComponent 1 (f.eval p.registers)) : Fin 4 → ℂ)‖ ≤
        M+‖f (registerSlot 0)‖*(2*(M : ℝ)^2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [affine_linear_at_unit,Fin.sum_univ_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (hf _) (mul_le_mul_of_nonneg_left (hfirst i) (norm_nonneg _))
  have hU : U.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
  have hV : V.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
  have hA : A.IsHomogeneous 2 := homogeneousComponent_isHomogeneous _ _
  have hB (i j : Fin 4) : B i j = x i*y j+y i*x j := by
    change quadraticPolarization (U*V) i j = _
    rw [quadraticPolarization,homogeneousComponent_eq_self (hU.mul hV),polarization_mul_linear hU hV]
  have hdiag := (fullW_actual_readout_direction_bounds l r u v g hs).2.2.2
  have hw := W_factor_wedge_bound x y B hB hdiag
  have hL : L.IsHomogeneous 1 := (hV.C_mul _).add (hU.C_mul _)
  have heval : (fun i => eval (Pi.single i 1) L : Fin 4 → ℂ) = c • y+d • x := by
    funext i
    simp [L,x,y,Pi.smul_apply,smul_eq_mul]
  obtain ⟨i,hi⟩ := hamp
  have hcomb : ‖B 0 2‖ ≤ 16*(M : ℝ)^2*‖(fun i => eval (Pi.single i 1) L : Fin 4 → ℂ)‖ := by
    rw [heval]
    rcases hi with hi | hi
    · exact amplified_factor_combination x y c d _ _ hR hw (hrise u hu)
        (hi.trans_le (norm_le_pi_norm x i))
    · have hw' : ‖B 0 2‖/2 ≤ ‖y 0*x 2-x 0*y 2‖ := by rwa [norm_sub_rev]
      rw [add_comm]
      exact amplified_factor_combination y x d c _ _ hR hw' (hrise v hv)
        (hi.trans_le (norm_le_pi_norm y i))
  have hprod := cubic_product_controls_pivot κ hκ hκ₀ (C b*A) L (hA.C_mul _) hL
  have hcub := cubic_coefficient_norm_le q 0
  rw [twoProduct_cubic_output l r u v g 0] at hcub
  change ‖coefficientsInBox (ambient := 5) (C b*A*L)‖ ≤ ε at hcub
  have hscale : quadraticPolarization (C b*A) 0 2 = b*quadraticPolarization A 0 2 := by
    rw [← smul_eq_C_mul,quadraticPolarization,quadraticPolarization,map_smul,map_smul,
      Matrix.smul_apply,smul_eq_mul]
  rw [hscale,norm_mul] at hprod
  have hA' : A = quadraticGenerators q.program 1 := by
    change homogeneousComponent 2 (l.eval Program.empty.registers*r.eval Program.empty.registers) = _
    rw [homogeneousComponent_two_mul]
    have hq (f : AffineForm 4 0) : homogeneousComponent 2 (f.eval Program.empty.registers) = 0 := by
      rw [affine_quadratic]
      simp
    rw [hq,hq]
    simp only [zero_mul,mul_zero,zero_add,add_zero]
    rfl
  change κ*(‖b‖*‖quadraticPolarization (quadraticGenerators q.program 1) 0 2‖*‖B 0 2‖) ≤ _
  rw [← hA']
  calc
    _ ≤ κ*(‖b‖*‖quadraticPolarization A 0 2‖*
      (16*(M : ℝ)^2*‖(fun i => eval (Pi.single i 1) L : Fin 4 → ℂ)‖)) := by gcongr
    _ = (16*(M : ℝ)^2)*(κ*(‖b‖*‖quadraticPolarization A 0 2‖)*
        ‖(fun i => eval (Pi.single i 1) L : Fin 4 → ℂ)‖) := by ring
    _ ≤ (16*(M : ℝ)^2)*(625*ε) :=
      mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left hcub (by norm_num)))
        (by positivity)
    _ = _ := by ring

/-- In the amplified branch the full error has a uniform fifth-power
barrier in the original raw height. -/
theorem fullW_exists_amplified_power_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ (l r : AffineForm 4 0) (u v : AffineForm 4 1)
      (g : Fin 2 → AffineForm 4 2) (M : ℕ), 1 ≤ M →
      let p := Program.empty.push l r
      let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
      let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
      slotHeight q ≤ M → ε ≤ 1/64 →
      (∃ i : Fin 4, 2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (u.eval p.registers))‖ ∨
        2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (v.eval p.registers))‖) →
      1 ≤ K*(ε*(M : ℝ)^5)^4 := by
  obtain ⟨κ,hκ₀,hκ⟩ := exists_boxProduct_norm_lower 4 2 2 5 (by decide)
  let K : ℝ := (512*2048*4*18^2)*(10000/κ)^2
  refine ⟨K,by positivity,?_⟩
  intro l r u v g M hM p q ε hslot hs hamp
  have hε : 0 ≤ ε := dist_nonneg
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let A := quadraticPolarization (quadraticGenerators q.program 1)
  let B := quadraticPolarization (quadraticGenerators q.program 0)
  let b := g 0 (registerSlot 0)
  let d := g 0 (registerSlot 1)*g 1 (registerSlot 0)-b*g 1 (registerSlot 1)
  have hh := cubics_of_amplified_operands l r u v g M hM κ hκ₀ hκ hslot hs hamp
  change κ*(‖b‖*‖A 0 2‖*‖B 0 2‖) ≤ 10000*(M : ℝ)^2*ε at hh
  have hprod : ‖b‖*‖A 0 2‖*‖B 0 2‖ ≤ (10000/κ)*(M : ℝ)^2*ε := by
    rw [show (10000/κ)*(M : ℝ)^2*ε = (10000*(M : ℝ)^2*ε)/κ by ring,
      le_div_iff₀ hκ₀]
    convert hh using 1
    ring
  have hD : ‖d‖ ≤ 2*(M : ℝ)^2 := by
    have hg (i j : Fin 2) : ‖g i (registerSlot j)‖ ≤ (M : ℝ) :=
      (slotHeight_le_iff q M).1 hslot (.inr (i,registerSlot j))
    calc
      _ ≤ ‖g 0 (registerSlot 1)*g 1 (registerSlot 0)‖ + ‖b*g 1 (registerSlot 1)‖ :=
        norm_sub_le _ _
      _ ≤ (M : ℝ)*(M : ℝ)+(M : ℝ)*(M : ℝ) := by
        rw [norm_mul,norm_mul]
        gcongr <;> exact hg _ _
      _ = _ := by ring
  have hB : ‖B 0 2‖ ≤ 18*(M : ℝ)^6 := by
    simpa [B] using twoProduct_generator_bound q M hM hslot 0 0 2
  obtain ⟨_,h1,h2,_⟩ := fullW_actual_readout_direction_bounds l r u v g hs
  change 1 ≤ 512*ε*(‖b‖*‖B 0 2‖)^2 at h1
  change 1 ≤ 2048*ε*(‖d‖*‖A 0 2‖*‖B 0 2‖)^2 at h2
  calc
    1 ≤ (512*ε*(‖b‖*‖B 0 2‖)^2)*(2048*ε*(‖d‖*‖A 0 2‖*‖B 0 2‖)^2) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    _ = (512*2048)*ε^2*(‖d‖*‖B 0 2‖)^2*(‖b‖*‖A 0 2‖*‖B 0 2‖)^2 := by ring
    _ ≤ (512*2048)*ε^2*((2*(M : ℝ)^2)*(18*(M : ℝ)^6))^2*
        ((10000/κ)*(M : ℝ)^2*ε)^2 := by gcongr
    _ = K*ε^4*(M : ℝ)^20 := by dsimp [K]; ring
    _ = _ := by ring

/-- At a fixed sixth-power error budget, sufficiently large heights
exclude amplified effective linear coefficients. -/
theorem fullW_amplification_rigidity :
    ∃ K : ℝ, 0 < K ∧ ∀ (l r : AffineForm 4 0) (u v : AffineForm 4 1)
      (g : Fin 2 → AffineForm 4 2) (M : ℕ) (L : ℝ), 1 ≤ M → 0 ≤ L →
      K*L^4 < (M : ℝ)^4 →
      let p := Program.empty.push l r
      let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
      let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
      slotHeight q ≤ M → ε ≤ 1/64 → ε ≤ L/(M : ℝ)^6 →
      ∀ i : Fin 4,
        ‖eval (Pi.single i 1) (homogeneousComponent 1 (u.eval p.registers))‖ ≤ 2*(M : ℝ) ∧
        ‖eval (Pi.single i 1) (homogeneousComponent 1 (v.eval p.registers))‖ ≤ 2*(M : ℝ) := by
  obtain ⟨K,hK,h⟩ := fullW_exists_amplified_power_lower
  refine ⟨K,hK,?_⟩
  intro l r u v g M L hM hL hKLM p q ε hq hs hε i
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hdist : 0 ≤ ε := dist_nonneg
  have hb : ε*(M : ℝ)^5 ≤ L/(M : ℝ) := by
    calc
      _ ≤ (L/(M : ℝ)^6)*(M : ℝ)^5 :=
        mul_le_mul_of_nonneg_right hε (by positivity)
      _ = _ := by field_simp
  have ht : K*(L/(M : ℝ))^4 < 1 := by
    rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)]
    exact hKLM
  by_contra hn
  have hamp : _ ∨ _ := (not_and_or.mp hn).imp (fun h => lt_of_not_ge h) (fun h => lt_of_not_ge h)
  have hf := h l r u v g M hM hq hs ⟨i,hamp⟩
  change 1 ≤ K*(ε*(M : ℝ)^5)^4 at hf
  have hh : K*(ε*(M : ℝ)^5)^4 ≤ K*(L/(M : ℝ))^4 := by
    gcongr
  exact (not_lt_of_ge (hf.trans hh)) ht

/-- The unrestricted two-product W law in the raw-slot and full
degree-four coefficient norms. -/
theorem fullW_exists_sharp_witness_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : TupleProgram 4 2 (Fin 2)) (M : ℕ), 1 ≤ M →
      slotHeight p ≤ M → c / (M : ℝ)^6 ≤
        dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  obtain ⟨K,hK,hampPower⟩ := fullW_exists_amplified_power_lower
  let c := min (1/32768 : ℝ) (1/K)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc₁ : c ≤ (1/32768 : ℝ) := min_le_left _ _
  refine ⟨c,hc,?_⟩
  rintro ⟨prog,g⟩ M hM hslot
  cases prog with
  | push p u v =>
    cases p with
    | push p l r =>
      cases p with
      | empty =>
        let p := Program.empty.push l r
        let q : TupleProgram 4 2 (Fin 2) := ⟨p.push u v,g⟩
        let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates q)
        have hε : 0 ≤ ε := dist_nonneg
        have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
        have hp : 0 < (M : ℝ) := by linarith
        change _ ≤ ε
        by_cases hs : ε ≤ 1/64
        ·
          by_cases hamp : ∃ i : Fin 4,
            2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (u.eval p.registers))‖ ∨
            2*(M : ℝ) < ‖eval (Pi.single i 1) (homogeneousComponent 1 (v.eval p.registers))‖
          · have hf := hampPower l r u v g M hM hslot hs hamp
            change 1 ≤ K*(ε*(M : ℝ)^5)^4 at hf
            have he : 1 ≤ K*(ε*(M : ℝ)^6)^4 := by
              have hm56 : (M : ℝ)^5 ≤ (M : ℝ)^6 := pow_le_pow_right₀ hm (by decide)
              have hx := mul_le_mul_of_nonneg_left hm56 hε
              exact hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 4) hK.le)
            rw [div_le_iff₀ (by positivity)]
            by_contra! hn
            have hlt : ε*(M : ℝ)^6 < 1 := hn.trans_le (hc₁.trans (by norm_num))
            have hpow : (ε*(M : ℝ)^6)^4 ≤ ε*(M : ℝ)^6 := by
              simpa using pow_le_pow_of_le_one (show 0 ≤ ε*(M : ℝ)^6 by positivity) hlt.le
                (show 1 ≤ 4 by decide)
            have hkc : K*c ≤ 1 := by
              have hh : c ≤ 1/K := min_le_right _ _
              have hhh := (le_div_iff₀ hK).mp hh
              linarith only [hhh]
            have hstrict := mul_lt_mul_of_pos_left hn hK
            have hbound := mul_le_mul_of_nonneg_left hpow hK.le
            linarith
          · push Not at hamp
            have hh := fullW_unamplified_witness_error_lower l r u v g M hM 2 (by norm_num)
              hslot (by simpa only [Nat.cast_ofNat] using hamp)
            calc
              _ ≤ (1/32768 : ℝ)/(M : ℝ)^6 := div_le_div_of_nonneg_right hc₁ (by positivity)
              _ ≤ ε := by convert hh using 1; ring
        · rw [div_le_iff₀ (by positivity)]
          have hpow : 1 ≤ (M : ℝ)^6 := one_le_pow₀ hm
          have hsmall : (1/64 : ℝ) < ε := lt_of_not_ge hs
          have hle := le_mul_of_one_le_right hε hpow
          linarith only [hc₁,hsmall,hle]

/-- At two unrestricted products, the attained bounded-slot error has
matching sixth-power lower and upper bounds. -/
theorem fullW_boundedSlotError_sharp :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 1 ≤ M →
      c / (M : ℝ)^6 ≤ boundedSlotError M
        (BilinearTensor.encodeTensor 2 BilinearTensor.W) ∧
      boundedSlotError M
        (BilinearTensor.encodeTensor 2 BilinearTensor.W) ≤ 1 / (4*(M : ℝ)^6) := by
  obtain ⟨c,hc,h⟩ := fullW_exists_sharp_witness_lower
  refine ⟨c,hc,fun M hM => ⟨?_, fullW_boundedSlotError_le M hM⟩⟩
  obtain ⟨p,hp,he⟩ := boundedSlotError_attained M (BilinearTensor.encodeTensor 2 BilinearTensor.W)
  rw [he]
  exact h p M hM hp


end

end Incidence.ProductWitnessTangent
