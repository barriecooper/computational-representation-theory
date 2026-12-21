module

public import CRT.Algebraic.Deformation.Lifting.JointQuadraticResources

/-!
# Exact versus limiting realization of two quadratic outputs

The first output adds two mixed monomials and the second is a single product. The question
concerns every coefficient, including those required to vanish. The exact minimum and the
minimum in coefficient space closure differ even when gates can reuse earlier products.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

noncomputable section

/-- With inputs numbered from zero the outputs are `x₀ x₃ + x₁ x₂` and `x₀ x₂`. Keeping both
outputs fixes the sharing problem. -/
abbrev targetW : Fin 2 → Polynomials 4 := BilinearTensor.tensorPolynomial BilinearTensor.W

private theorem targetW_formula :
    targetW 0 = (X 0 : Polynomials 4) * X 3 + X 1 * X 2 ∧
    targetW 1 = (X 0 : Polynomials 4) * X 2 := by
  constructor <;>
    norm_num [BilinearTensor.tensorPolynomial, BilinearTensor.crossExponent, BilinearTensor.W,
      Fin.sum_univ_two, X, monomial_mul_monomial]

theorem targetW_homogeneous (i : Fin 2) : (targetW i).IsHomogeneous 2 := by
  have hl (j : Fin 4) := isHomogeneous_X ℂ j
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [targetW_formula.1]
    exact ((hl 0).mul (hl 3)).add ((hl 1).mul (hl 2))
  · rw [targetW_formula.2]
    exact (hl 0).mul (hl 2)

private theorem targetW_independent : LinearIndependent ℂ targetW := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have h (u v : Fin 2) :=
    congrArg (lcoeff (R := ℂ) (BilinearTensor.crossExponent u v)) hw
  simp only [map_sum, map_smul, lcoeff_apply, BilinearTensor.tensorPolynomial_mixed, map_zero] at h
  have h₀ := h 0 1
  have h₁ := h 0 0
  norm_num [Fin.sum_univ_two, BilinearTensor.W] at h₀ h₁
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> assumption

private theorem pencil_minor (w : Fin 2 → ℂ) :
    (quadraticPolarization (∑ i, w i • targetW i)).submatrix
      (![0,1,3] : Fin 3 → Fin 4) (![0,2,3] : Fin 3 → Fin 4) =
        !![0,w 1,w 0; 0,w 0,0; w 0,0,0] := by
  let rows : Fin 3 → Fin 4 := ![0,1,3]
  let cols : Fin 3 → Fin 4 := ![0,2,3]
  change ((quadraticPolarization _).submatrix rows cols) = _
  have hl (j : Fin 4) := isHomogeneous_X ℂ j
  have h (u v : Fin 4) :
      quadraticPolarization (∑ i, w i • targetW i) u v =
        w 0 * (polarization ((X 0 : Polynomials 4) * X 3) u v +
          polarization ((X 1 : Polynomials 4) * X 2) u v) +
        w 1 * polarization ((X 0 : Polynomials 4) * X 2) u v := by
    unfold quadraticPolarization
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul,
      homogeneousComponent_eq_self (targetW_homogeneous 0),
      homogeneousComponent_eq_self (targetW_homogeneous 1)]
    simp only [targetW_formula, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
  ext u v
  change quadraticPolarization (∑ i, w i • targetW i) (rows u) (cols v) = _
  rw [h, polarization_mul_linear (hl 0) (hl 3), polarization_mul_linear (hl 1) (hl 2),
    polarization_mul_linear (hl 0) (hl 2)]
  fin_cases u <;> fin_cases v <;> norm_num [rows, cols, Pi.single_apply, Fin.ext_iff]

private theorem pencil_rank (w : Fin 2 → ℂ) (hw : w 0 ≠ 0) :
    3 ≤ (quadraticPolarization (∑ i, w i • targetW i)).rank := by
  let rows : Fin 3 → Fin 4 := ![0,1,3]
  let cols : Fin 3 → Fin 4 := ![0,2,3]
  let M := (quadraticPolarization (∑ i, w i • targetW i)).submatrix rows cols
  have hM : M = !![0, w 1, w 0; 0, w 0, 0; w 0, 0, 0] := pencil_minor w
  have hd : M.det ≠ 0 := by
    rw [hM, Matrix.det_fin_three]
    simp [hw]
  have hr := Matrix.rank_submatrix_le (quadraticPolarization (∑ i, w i • targetW i)) rows cols
  change M.rank ≤ _ at hr
  simpa [Matrix.rank_of_det_ne_zero hd] using hr

private theorem product_three_bound {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    {a b c x y z : ℂ}
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hax : ‖a-x‖ ≤ δ) (hby : ‖b-y‖ ≤ δ) (hcz : ‖c-z‖ ≤ δ) :
    ‖a*b*c-x*y*z‖ ≤ 3*B^2*δ := by
  rw [show a*b*c-x*y*z = (a-x)*b*c+x*(b-y)*c+x*y*(c-z) by ring]
  have h₁ : ‖(a-x)*b*c‖ ≤ δ*B*B := by
    simp only [norm_mul]
    gcongr
  have h₂ : ‖x*(b-y)*c‖ ≤ B*δ*B := by
    simp only [norm_mul]
    gcongr
  have h₃ : ‖x*y*(c-z)‖ ≤ B*B*δ := by
    simp only [norm_mul]
    gcongr
  have h := norm_add_le ((a-x)*b*c+x*(b-y)*c) (x*y*(c-z))
  have h' := norm_add_le ((a-x)*b*c) (x*(b-y)*c)
  linarith

theorem det_three_bound {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (A D : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B)
    (he : ∀ i j, ‖A i j - D i j‖ ≤ δ) :
    ‖A.det - D.det‖ ≤ 18*B^2*δ := by
  have prod (i j k l m n : Fin 3) :
      ‖A i j * A k l * A m n - D i j * D k l * D m n‖ ≤ 3*B^2*δ :=
    product_three_bound hB hδ (hA k l) (hA m n) (hD i j) (hD k l)
      (he i j) (he k l) (he m n)
  let p1 := A 0 0 * A 1 1 * A 2 2 - D 0 0 * D 1 1 * D 2 2
  have h1 : ‖p1‖ ≤ 3*B^2*δ := prod 0 0 1 1 2 2
  let p2 := A 0 0 * A 1 2 * A 2 1 - D 0 0 * D 1 2 * D 2 1
  have h2 : ‖p2‖ ≤ 3*B^2*δ := prod 0 0 1 2 2 1
  let p3 := A 0 1 * A 1 0 * A 2 2 - D 0 1 * D 1 0 * D 2 2
  have h3 : ‖p3‖ ≤ 3*B^2*δ := prod 0 1 1 0 2 2
  let p4 := A 0 1 * A 1 2 * A 2 0 - D 0 1 * D 1 2 * D 2 0
  have h4 : ‖p4‖ ≤ 3*B^2*δ := prod 0 1 1 2 2 0
  let p5 := A 0 2 * A 1 0 * A 2 1 - D 0 2 * D 1 0 * D 2 1
  have h5 : ‖p5‖ ≤ 3*B^2*δ := prod 0 2 1 0 2 1
  let p6 := A 0 2 * A 1 1 * A 2 0 - D 0 2 * D 1 1 * D 2 0
  have h6 : ‖p6‖ ≤ 3*B^2*δ := prod 0 2 1 1 2 0
  rw [show A.det - D.det = p1 - p2 - p3 + p4 + p5 - p6 by
    simp only [Matrix.det_fin_three, p1,p2,p3,p4,p5,p6]
    ring]
  linarith only [norm_sub_le (p1 - p2 - p3 + p4 + p5) p6,
    norm_add_le (p1 - p2 - p3 + p4) p5, norm_add_le (p1 - p2 - p3) p4,
    norm_sub_le (p1 - p2) p3, norm_sub_le p1 p2, h1,h2,h3,h4,h5,h6]

/-- Entrywise perturbations of the W pencil cannot make the three-row
minor vanish unless the weight of its first direction is small. -/
theorem fullW_pencil_minor_stability (w : Fin 2 → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hw : ∀ i, ‖w i‖ ≤ B)
    (D : Matrix (Fin 3) (Fin 3) ℂ) (hz : D.det = 0)
    (he : ∀ i j, ‖(!![0,w 1,w 0; 0,w 0,0; w 0,0,0] :
        Matrix (Fin 3) (Fin 3) ℂ) i j - D i j‖ ≤ δ) :
    ‖w 0‖^3 ≤ 18*(B+δ)^2*δ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![0,w 1,w 0; 0,w 0,0; w 0,0,0]
  have ha (i j : Fin 3) : ‖A i j‖ ≤ B := by
    fin_cases i <;> fin_cases j <;> simp [A,hB,hw]
  have hd (i j : Fin 3) : ‖D i j‖ ≤ B+δ := by
    have h := norm_sub_le (A i j) (A i j - D i j)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (ha i j) (he i j))
  have h := det_three_bound (add_nonneg hB hδ) hδ A D
    (fun i j => (ha i j).trans (le_add_of_nonneg_right hδ)) hd he
  have det : A.det = -(w 0)^3 := by
    rw [Matrix.det_fin_three]
    simp [A]
    ring
  simpa only [det,hz,sub_zero,norm_neg,norm_pow] using h

/-- Actual polarization matrices of rank at most two obey the
quantitative pencil obstruction on the indicated three-by-three minor. -/
theorem fullW_rank_two_pencil_stability (w : Fin 2 → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hw : ∀ i, ‖w i‖ ≤ B)
    (D : Matrix (Fin 4) (Fin 4) ℂ) (hr : D.rank ≤ 2)
    (he : ∀ i j, ‖quadraticPolarization (∑ a, w a • targetW a) i j - D i j‖ ≤ δ) :
    ‖w 0‖^3 ≤ 18*(B+δ)^2*δ := by
  let rows : Fin 3 → Fin 4 := ![0,1,3]
  let cols : Fin 3 → Fin 4 := ![0,2,3]
  have hzero : (D.submatrix rows cols).det = 0 := by
    by_contra hn
    have hb := (Matrix.rank_submatrix_le D rows cols).trans hr
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hb
    omega
  apply fullW_pencil_minor_stability w B δ hB hδ hw _ hzero
  intro i j
  have hs := congrFun (congrFun (pencil_minor w) i) j
  change quadraticPolarization (∑ a, w a • targetW a) (rows i) (cols j) = _ at hs
  rw [← hs]
  exact he (rows i) (cols j)

theorem affine_quadratic (f : AffineForm r t) (v : Fin t → Polynomials r) :
    homogeneousComponent 2 (f.eval v) =
      ∑ j, C (f (registerSlot j)) * homogeneousComponent 2 (v j) := by
  rw [← evaluateForm_baseline, evaluateForm_slots]
  simp only [map_add, map_sum, homogeneousComponent_C_mul]
  have hc (z : ℂ) : homogeneousComponent 2 (C z : Polynomials r) = 0 := by
    rw [homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    norm_num
  have hx (j : Fin r) : homogeneousComponent 2 (X j : Polynomials r) = 0 := by
    rw [homogeneousComponent_of_mem (isHomogeneous_X ℂ j)]
    norm_num
  simp [hc,hx]

theorem affine_constant (f : AffineForm r t) (v : Fin t → Polynomials r) :
    (f.eval v).coeff 0 = f (constantSlot r t) + ∑ j, f (registerSlot j) * (v j).coeff 0 := by
  change constantCoeff (f.eval v) = f (constantSlot r t) +
    ∑ j, f (registerSlot j) * constantCoeff (v j)
  simp only [← eval_zero]
  rw [← evaluateForm_baseline, evaluateForm_map, evaluateForm_slots]
  simp

/-- Explicit chronological readout weights of the two quadratic
generators. The second product's constant parts feed the earlier quadratic
generator, including when both last operands use the first register. -/
theorem twoProduct_quadratic_weights (a b : AffineForm r 0) (c d : AffineForm r 1)
    (g : ι → AffineForm r 2) (i : ι) :
    let p := Program.empty.push a b
    let q : TupleProgram r 2 ι := ⟨p.push c d,g⟩
    let gamma := (c.eval p.registers).coeff 0 * d (registerSlot 0) +
      c (registerSlot 0) * (d.eval p.registers).coeff 0
    homogeneousComponent 2 (q.output i) =
      C (g i (registerSlot 0)) * quadraticGenerators q.program 0 +
      C (g i (registerSlot 1) + g i (registerSlot 0) * gamma) *
        quadraticGenerators q.program 1 := by
  let p := Program.empty.push a b
  change homogeneousComponent 2 ((g i).eval (p.push c d).registers) = _
  have hpre : homogeneousComponent 2 (p.registers 0) = quadraticGenerators p 0 := by
    change homogeneousComponent 2 (a.eval Program.empty.registers * b.eval Program.empty.registers) = _
    rw [homogeneousComponent_two_mul, affine_quadratic a, affine_quadratic b]
    simp [quadraticGenerators, p, Program.output]
  rw [affine_quadratic, Fin.sum_univ_two]
  change C (g i (registerSlot 0)) * homogeneousComponent 2 (c.eval p.registers * d.eval p.registers) +
    C (g i (registerSlot 1)) * homogeneousComponent 2 (p.registers 0) = _
  rw [homogeneousComponent_two_mul, homogeneousComponent_zero, homogeneousComponent_zero,
    affine_quadratic, affine_quadratic, Fin.sum_univ_one, Fin.sum_univ_one, hpre]
  change _ = C (g i (registerSlot 0)) *
    (homogeneousComponent 1 (c.eval p.registers) * homogeneousComponent 1 (d.eval p.registers)) +
    C (_ + _ * (_ * _ + _ * _)) * quadraticGenerators p 0
  simp only [map_add,map_mul]
  ring

/-- At height M, the effective quadratic weights are bounded by M
and by M plus the contribution from the two inherited constant terms. -/
theorem twoProduct_effective_weight_bound [Fintype ι]
    (a b : AffineForm r 0) (c d : AffineForm r 1) (g : ι → AffineForm r 2) (i : ι)
    (M : ℕ) (hM : 1 ≤ M)
    (h : slotHeight (⟨(Program.empty.push a b).push c d,g⟩ : TupleProgram r 2 ι) ≤ M) :
    let p := Program.empty.push a b
    let gamma := (c.eval p.registers).coeff 0 * d (registerSlot 0) +
      c (registerSlot 0) * (d.eval p.registers).coeff 0
    ‖g i (registerSlot 0)‖ ≤ (M : ℝ) ∧
      ‖g i (registerSlot 1) + g i (registerSlot 0) * gamma‖ ≤ 5 * (M : ℝ)^5 := by
  let q : TupleProgram r 2 ι := ⟨(Program.empty.push a b).push c d,g⟩
  have hs := (slotHeight_le_iff q M).1 h
  have ha (j : Fin (1+(r+0))) : ‖a j‖ ≤ (M : ℝ) := by
    simpa only [q,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
      hs (.inl ⟨(Fin.last 0).castSucc,false,j⟩)
  have hb (j : Fin (1+(r+0))) : ‖b j‖ ≤ (M : ℝ) := by
    simpa only [q,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
      hs (.inl ⟨(Fin.last 0).castSucc,true,j⟩)
  have hc (j : Fin (1+(r+1))) : ‖c j‖ ≤ (M : ℝ) := by
    simpa only [q,slotValue,operands,Fin.lastCases_last] using hs (.inl ⟨Fin.last 1,false,j⟩)
  have hd (j : Fin (1+(r+1))) : ‖d j‖ ≤ (M : ℝ) := by
    simpa only [q,slotValue,operands,Fin.lastCases_last] using hs (.inl ⟨Fin.last 1,true,j⟩)
  have hg (j : Fin 2) : ‖g i (registerSlot j)‖ ≤ (M : ℝ) := hs (.inr (i,registerSlot j))
  let p := Program.empty.push a b
  have hp : ‖(p.registers 0).coeff 0‖ ≤ (M : ℝ)^2 := by
    change ‖constantCoeff (a.eval Program.empty.registers * b.eval Program.empty.registers)‖ ≤ _
    rw [map_mul, norm_mul]
    change ‖(a.eval Program.empty.registers).coeff 0‖ * ‖(b.eval Program.empty.registers).coeff 0‖ ≤ _
    rw [affine_constant, affine_constant]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_two]
    gcongr
    · exact ha _
    · exact hb _
  have hR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hR3 : (M : ℝ) ≤ (M : ℝ)^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ (M : ℝ) by positivity)
      (show 0 ≤ (M : ℝ)^2-1 by nlinarith)]
  have hconst (f : AffineForm r 1) (hf : ∀ j, ‖f j‖ ≤ (M : ℝ)) :
      ‖(f.eval p.registers).coeff 0‖ ≤ 2 * (M : ℝ)^3 := by
    rw [affine_constant, Fin.sum_univ_one]
    have hm : ‖f (registerSlot 0) * (p.registers 0).coeff 0‖ ≤ (M : ℝ)^3 := by
      rw [norm_mul, pow_succ]
      calc
        _ ≤ (M : ℝ) * (M : ℝ)^2 := by gcongr; exact hf _
        _ = _ := by ring
    linarith only [norm_add_le (f (constantSlot r 1))
      (f (registerSlot 0) * (p.registers 0).coeff 0), hf (constantSlot r 1), hm, hR3]
  refine ⟨hg 0,?_⟩
  let x := (c.eval p.registers).coeff 0 * d (registerSlot 0)
  let y := c (registerSlot 0) * (d.eval p.registers).coeff 0
  change ‖g i (registerSlot 1) + g i (registerSlot 0) * (x+y)‖ ≤ _
  have hx : ‖x‖ ≤ 2*(M : ℝ)^4 := by
    rw [show x = _ from rfl, norm_mul]
    calc
      _ ≤ (2*(M : ℝ)^3)*(M : ℝ) := by gcongr; exact hconst c hc; exact hd _
      _ = _ := by ring
  have hy : ‖y‖ ≤ 2*(M : ℝ)^4 := by
    rw [show y = _ from rfl, norm_mul]
    calc
      _ ≤ (M : ℝ)*(2*(M : ℝ)^3) := by gcongr; exact hc _; exact hconst d hd
      _ = _ := by ring
  have hz : ‖x+y‖ ≤ 4*(M : ℝ)^4 := by linarith only [norm_add_le x y,hx,hy]
  have hprod : ‖g i (registerSlot 0) * (x+y)‖ ≤ 4*(M : ℝ)^5 := by
    rw [norm_mul]
    calc
      _ ≤ (M : ℝ)*(4*(M : ℝ)^4) := by gcongr; exact hg 0
      _ = _ := by ring
  have hR5 : (M : ℝ) ≤ (M : ℝ)^5 := by
    calc
      (M : ℝ) = (M : ℝ)*1 := by ring
      _ ≤ (M : ℝ)*(M : ℝ)^4 := by gcongr; exact one_le_pow₀ hR
      _ = _ := by ring
  linarith only [norm_add_le (g i (registerSlot 1)) (g i (registerSlot 0) * (x+y)),
    hg 1,hprod,hR5]

theorem homogeneous_one_mul (a b : Polynomials r) :
    homogeneousComponent 1 (a*b) =
      homogeneousComponent 0 a * homogeneousComponent 1 b +
      homogeneousComponent 1 a * homogeneousComponent 0 b := by
  induction a using MvPolynomial.induction_on' with
  | add a a' ha ha' =>
    simp only [add_mul,map_add,ha,ha']
    ring
  | monomial d c =>
    induction b using MvPolynomial.induction_on' with
    | add b b' hb hb' =>
      simp only [mul_add,map_add,hb,hb']
      ring
    | monomial e k =>
      rw [monomial_mul_monomial]
      simp only [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial k rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial (c*k) rfl), map_add Finsupp.degree]
      split_ifs <;> first | omega | simp [monomial_mul_monomial]

theorem affine_linear_at_unit (f : AffineForm r t) (v : Fin t → Polynomials r)
    (i : Fin r) :
    eval (Pi.single i 1) (homogeneousComponent 1 (f.eval v)) =
      f (inputSlot t i) + ∑ j, f (registerSlot j) *
        eval (Pi.single i 1) (homogeneousComponent 1 (v j)) := by
  classical
  rw [← evaluateForm_baseline, evaluateForm_slots]
  simp only [map_add,map_sum,homogeneousComponent_C_mul]
  have hc (z : ℂ) : homogeneousComponent 1 (C z : Polynomials r) = 0 := by
    rw [homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    norm_num
  simp [hc, homogeneousComponent_eq_self (isHomogeneous_X ℂ _), Pi.single_apply,eq_comm]

theorem norm_two_products {a b c d : ℂ} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ A) (hd : ‖d‖ ≤ B) :
    ‖a*b+c*d‖ ≤ 2*(A*B) := by
  have h₁ : ‖a*b‖ ≤ A*B := by rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h₂ : ‖c*d‖ ≤ A*B := by rw [norm_mul]; exact mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)
  linarith only [norm_add_le (a*b) (c*d),h₁,h₂]

/-- The newest generator can inherit linear terms through the first
register. The newest and earlier polarization bounds are 18M⁶ and 2M², respectively. -/
theorem twoProduct_generator_bound [Fintype ι] (q : TupleProgram r 2 ι)
    (M : ℕ) (hM : 1 ≤ M) (h : slotHeight q ≤ M) (j : Fin 2) (u v : Fin r) :
    ‖quadraticPolarization (quadraticGenerators q.program j) u v‖ ≤ (if j = 0 then 18*(M : ℝ)^6 else 2*(M : ℝ)^2) := by
  obtain ⟨p,g⟩ := q
  cases p with
  | push p c d =>
    cases p with
    | push p a b =>
      cases p with
      | empty =>
        let p := Program.empty.push a b
        let q : TupleProgram r 2 ι := ⟨p.push c d,g⟩
        have hs := (slotHeight_le_iff q M).1 h
        have ha (s : Fin (1+(r+0))) : ‖a s‖ ≤ (M : ℝ) := by
          simpa only [q,p,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
            hs (.inl ⟨(Fin.last 0).castSucc,false,s⟩)
        have hb (s : Fin (1+(r+0))) : ‖b s‖ ≤ (M : ℝ) := by
          simpa only [q,p,slotValue,operands,Fin.lastCases_castSucc,Fin.lastCases_last] using
            hs (.inl ⟨(Fin.last 0).castSucc,true,s⟩)
        have hc (s : Fin (1+(r+1))) : ‖c s‖ ≤ (M : ℝ) := by
          simpa only [q,p,slotValue,operands,Fin.lastCases_last] using hs (.inl ⟨Fin.last 1,false,s⟩)
        have hd (s : Fin (1+(r+1))) : ‖d s‖ ≤ (M : ℝ) := by
          simpa only [q,p,slotValue,operands,Fin.lastCases_last] using hs (.inl ⟨Fin.last 1,true,s⟩)
        have hR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
        have hR3 : (M : ℝ) ≤ (M : ℝ)^3 := by
          calc
            (M : ℝ) = (M : ℝ)*1 := by ring
            _ ≤ (M : ℝ)*(M : ℝ)^2 := by gcongr; exact one_le_pow₀ hR
            _ = _ := by ring
        have hlin (i : Fin r) : ‖eval (Pi.single i 1)
            (homogeneousComponent 1 (p.registers 0))‖ ≤ 2*(M : ℝ)^2 := by
          change ‖eval (Pi.single i 1)
            (homogeneousComponent 1 (a.eval Program.empty.registers * b.eval Program.empty.registers))‖ ≤ _
          rw [homogeneous_one_mul]
          simp only [homogeneousComponent_zero,map_add,map_mul,eval_C,affine_constant,
            affine_linear_at_unit,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
          simpa only [pow_two] using norm_two_products (ha _) (hb _) (ha _) (hb _)
        have hlast (f : AffineForm r 1) (hf : ∀ s, ‖f s‖ ≤ (M : ℝ)) (i : Fin r) :
            ‖eval (Pi.single i 1) (homogeneousComponent 1 (f.eval p.registers))‖ ≤ 3*(M : ℝ)^3 := by
          rw [affine_linear_at_unit,Fin.sum_univ_one]
          have hmul : ‖f (registerSlot 0) * eval (Pi.single i 1)
              (homogeneousComponent 1 (p.registers 0))‖ ≤ 2*(M : ℝ)^3 := by
            rw [norm_mul]
            calc
              _ ≤ (M : ℝ)*(2*(M : ℝ)^2) := mul_le_mul (hf _) (hlin i) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          linarith only [norm_add_le (f (inputSlot 1 i))
            (f (registerSlot 0) * eval (Pi.single i 1) (homogeneousComponent 1 (p.registers 0))),
            hf (inputSlot 1 i),hmul,hR3]
        have hgen (A B : Polynomials r) (hA : A.IsHomogeneous 1) (hB : B.IsHomogeneous 1)
            (L : ℝ)
            (ha' : ∀ i, ‖eval (Pi.single i 1) A‖ ≤ L)
            (hb' : ∀ i, ‖eval (Pi.single i 1) B‖ ≤ L) :
            ‖quadraticPolarization (A*B) u v‖ ≤ 2*(L*L) := by
          rw [quadraticPolarization,homogeneousComponent_eq_self (hA.mul hB),
            polarization_mul_linear hA hB]
          exact norm_two_products (ha' u) (hb' v) (hb' u) (ha' v)
        fin_cases j
        · change _ ≤ 18*(M : ℝ)^6
          exact (hgen _ _ (homogeneousComponent_isHomogeneous 1 _) (homogeneousComponent_isHomogeneous 1 _)
            _ (hlast c hc) (hlast d hd)).trans_eq (by ring)
        · have hfirst (f : AffineForm r 0) (hf : ∀ s, ‖f s‖ ≤ (M : ℝ)) (i : Fin r) :
              ‖eval (Pi.single i 1) (homogeneousComponent 1 (f.eval Program.empty.registers))‖ ≤
                (M : ℝ) := by
              simp only [affine_linear_at_unit,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
              exact hf _
          change _ ≤ 2*(M : ℝ)^2
          exact (hgen _ _ (homogeneousComponent_isHomogeneous 1 _) (homogeneousComponent_isHomogeneous 1 _)
            _ (hfirst a ha) (hfirst b hb)).trans_eq (by ring)

theorem one_generator_rank (p : Program r t) (j : Fin t) :
    (quadraticPolarization (quadraticGenerators p j)).rank ≤ 2 := by
  obtain ⟨a,b,ha,hb,he⟩ := quadraticGenerators_factor p j
  rw [he]
  have hprod := ha.mul hb
  have hout := quadratic_output_of_factors hprod.totalDegree_le
    (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (fun _ => ha) (fun _ => hb)
    (by rw [homogeneousComponent_eq_self hprod, Fin.sum_univ_one])
  obtain ⟨q,hq⟩ := hout
  have hr := quadraticPolarization_rank_le q ()
  simpa [hq] using hr

theorem targetW_second_entry : quadraticPolarization (targetW 1) 0 2 = 1 := by
  rw [quadraticPolarization_offDiagonal _ (by decide)]
  change (targetW 1).coeff (BilinearTensor.crossExponent (m := 2) (n := 2) 0 0) = 1
  rw [BilinearTensor.tensorPolynomial_mixed]
  norm_num [BilinearTensor.W]


theorem fullW_pencil_matrix (w : Fin 2 → ℂ) :
    quadraticPolarization (∑ i, w i • targetW i) =
      !![0,0,w 1,w 0; 0,0,w 0,0; w 1,w 0,0,0; w 0,0,0,0] := by
  have hl (j : Fin 4) := isHomogeneous_X ℂ j
  ext u v
  change polarization (homogeneousComponent 2 (∑ i, w i • targetW i)) u v = _
  rw [Fin.sum_univ_two,map_add,map_smul,map_smul,
    homogeneousComponent_eq_self (targetW_homogeneous 0),
    homogeneousComponent_eq_self (targetW_homogeneous 1)]
  simp only [targetW_formula,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [polarization_mul_linear (hl 0) (hl 3),polarization_mul_linear (hl 1) (hl 2),
    polarization_mul_linear (hl 0) (hl 2)]
  fin_cases u <;> fin_cases v <;> norm_num [Pi.single_apply,Fin.ext_iff]

/-- The block inverse of the full W pencil yields a square-root
stability estimate for any singular perturbation in the entrywise norm. -/
theorem fullW_pencil_kernel_stability (w : Fin 2 → ℂ) (D : Matrix (Fin 4) (Fin 4) ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hD : D.det = 0)
    (he : ∀ i j, ‖quadraticPolarization (∑ a, w a • targetW a) i j - D i j‖ ≤ δ) :
    ‖w 0‖^2 ≤ 4*(‖w 0‖+‖w 1‖)*δ := by
  obtain ⟨v,hv,hDv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hD
  let A := quadraticPolarization (∑ a, w a • targetW a)
  let y := A *ᵥ v
  let E := 4*δ*‖v‖
  have hy (i : Fin 4) : ‖y i‖ ≤ E := by
    have hy' : y = (A-D) *ᵥ v := by
      rw [Matrix.sub_mulVec,hDv,sub_zero]
    rw [hy',Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j : Fin 4, ‖(A-D) i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, δ*‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Matrix.sub_apply]
        exact mul_le_mul (he i j) (norm_le_pi_norm v j) (norm_nonneg _) hδ
      _ = E := by simp [E]; ring
  have hy0 : y 0 = w 1*v 2 + w 0*v 3 := by
    change (A *ᵥ v) 0 = _
    rw [show A = _ from fullW_pencil_matrix w, Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    simp
  have hy1 : y 1 = w 0*v 2 := by
    change (A *ᵥ v) 1 = _
    rw [show A = _ from fullW_pencil_matrix w, Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    simp
  have hy2 : y 2 = w 1*v 0 + w 0*v 1 := by
    change (A *ᵥ v) 2 = _
    rw [show A = _ from fullW_pencil_matrix w, Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    simp
  have hy3 : y 3 = w 0*v 0 := by
    change (A *ᵥ v) 3 = _
    rw [show A = _ from fullW_pencil_matrix w, Matrix.mulVec,dotProduct,Fin.sum_univ_four]
    simp
  have bound (i j : Fin 4) : ‖w 0*y i - w 1*y j‖ ≤ (‖w 0‖+‖w 1‖)*E := by
    calc
      _ ≤ ‖w 0*y i‖ + ‖w 1*y j‖ := norm_sub_le _ _
      _ ≤ ‖w 0‖*E + ‖w 1‖*E := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _))
      _ = _ := by ring
  have hs (i : Fin 4) : ‖(w 0)^2*v i‖ ≤ (‖w 0‖+‖w 1‖)*E := by
    fin_cases i
    · change ‖(w 0)^2*v 0‖ ≤ _
      rw [show (w 0)^2*v 0 = w 0*y 3 by rw [hy3]; ring,norm_mul]
      exact (mul_le_mul_of_nonneg_left (hy 3) (norm_nonneg _)).trans (by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_right (norm_nonneg _))
    · change ‖(w 0)^2*v 1‖ ≤ _
      rw [show (w 0)^2*v 1 = w 0*y 2 - w 1*y 3 by rw [hy2,hy3]; ring]
      exact bound 2 3
    · change ‖(w 0)^2*v 2‖ ≤ _
      rw [show (w 0)^2*v 2 = w 0*y 1 by rw [hy1]; ring,norm_mul]
      exact (mul_le_mul_of_nonneg_left (hy 1) (norm_nonneg _)).trans (by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_add_of_nonneg_right (norm_nonneg _))
    · change ‖(w 0)^2*v 3‖ ≤ _
      rw [show (w 0)^2*v 3 = w 0*y 0 - w 1*y 1 by rw [hy0,hy1]; ring]
      exact bound 0 1
  have hnorm : ‖(w 0)^2 • v‖ ≤ (‖w 0‖+‖w 1‖)*E :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hs
  rw [norm_smul,norm_pow] at hnorm
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  calc
    _ ≤ _ := hnorm
    _ = _ := by dsimp [E]; ring
/-- Quantitative two-generator obstruction with separate bounds on the
effective output weights and the generator entries. -/
theorem fullW_bounded_generators_estimates
    (A G : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 2 → Fin 2 → ℂ)
    (B K : Fin 2 → ℝ) (ε : ℝ) (hB : ∀ j, 0 ≤ B j) (hK : ∀ j, 0 < K j) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (hc : ∀ i j, ‖c i j‖ ≤ B j) (hG : ∀ j u v, ‖G j u v‖ ≤ K j)
    (hr : ∀ j, (G j).rank ≤ 2)
    (ha : ∀ i, A i = c i 0 • G 0 + c i 1 • G 1)
    (he : ∀ i u v, ‖quadraticPolarization (targetW i) u v - A i u v‖ ≤ 2*ε) :
    ∃ j, (1/(4*K j))^3 ≤ 1800*(B j)^3*ε ∧
      (1/(4*K j))^2 ≤ 32*(B j)^2*ε := by
  have entry : 1/2 ≤ ‖A 1 0 2‖ := by
    have herr := he 1 0 2
    rw [targetW_second_entry] at herr
    have hx := norm_add_le (1 - A 1 0 2) (A 1 0 2)
    rw [sub_add_cancel,norm_one] at hx
    linarith
  have large : ∃ j : Fin 2, 1/(4*K j) ≤ ‖c 1 j‖ := by
    by_contra! hn
    have hmul (j : Fin 2) : ‖c 1 j * G j 0 2‖ < 1/4 := by
      rw [norm_mul]
      calc
        _ ≤ ‖c 1 j‖*K j := mul_le_mul_of_nonneg_left (hG j 0 2) (norm_nonneg _)
        _ < (1/(4*K j))*K j := mul_lt_mul_of_pos_right (hn j) (hK j)
        _ = _ := by field_simp [(hK j).ne']
    rw [ha] at entry
    change 1/2 ≤ ‖c 1 0 * G 0 0 2 + c 1 1 * G 1 0 2‖ at entry
    linarith only [entry,norm_add_le (c 1 0 * G 0 0 2) (c 1 1 * G 1 0 2),hmul 0,hmul 1]
  obtain ⟨j,hj⟩ := large
  have hBj := hB j
  have hKj := hK j
  let w : Fin 2 → ℂ := ![c 1 j, -(c 0 j)]
  let D := w 0 • A 0 + w 1 • A 1
  have hw (i : Fin 2) : ‖w i‖ ≤ B j := by
    fin_cases i
    · exact hc 1 j
    · simpa [w] using hc 0 j
  have hrD : D.rank ≤ 2 := by
    have hscalar : ∃ z : ℂ, ∃ j' : Fin 2, D = z • G j' := by
      fin_cases j
      · refine ⟨c 1 0*c 0 1-c 0 0*c 1 1,1,?_⟩
        ext u v
        simp only [D, ha, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change c 1 0 * (c 0 0 * G 0 u v + c 0 1 * G 1 u v) +
          -(c 0 0) * (c 1 0 * G 0 u v + c 1 1 * G 1 u v) = _
        ring
      · refine ⟨c 1 1*c 0 0-c 0 1*c 1 0,0,?_⟩
        ext u v
        simp only [D, ha, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change c 1 1 * (c 0 0 * G 0 u v + c 0 1 * G 1 u v) +
          -(c 0 1) * (c 1 0 * G 0 u v + c 1 1 * G 1 u v) = _
        ring
    obtain ⟨z,k,hz⟩ := hscalar
    rw [hz]
    by_cases hn : z = 0
    · simp [hn]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn)]
      exact hr k
  have hδ : 0 ≤ 4*(B j)*ε := by positivity
  have hnear (u v : Fin 4) :
      ‖quadraticPolarization (∑ i, w i • targetW i) u v - D u v‖ ≤ 4*(B j)*ε := by
    have hlin : quadraticPolarization (∑ i, w i • targetW i) u v =
        w 0 * quadraticPolarization (targetW 0) u v +
        w 1 * quadraticPolarization (targetW 1) u v := by
      unfold quadraticPolarization
      simp [Fin.sum_univ_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [hlin]
    change ‖w 0 * quadraticPolarization (targetW 0) u v +
      w 1 * quadraticPolarization (targetW 1) u v -
        (w 0 * A 0 u v + w 1 * A 1 u v)‖ ≤ _
    rw [show w 0 * quadraticPolarization (targetW 0) u v +
      w 1 * quadraticPolarization (targetW 1) u v - (w 0 * A 0 u v + w 1 * A 1 u v) =
        w 0 * (quadraticPolarization (targetW 0) u v - A 0 u v) +
        w 1 * (quadraticPolarization (targetW 1) u v - A 1 u v) by ring]
    exact (norm_two_products (hw 0) (he 0 u v) (hw 1) (he 1 u v)).trans_eq (by ring)
  have hminor := fullW_rank_two_pencil_stability w (B j) (4*(B j)*ε) (hB j) hδ hw D hrD hnear
  have hm : B j+4*(B j)*ε ≤ 5*(B j) := by
    have hp := mul_nonneg (hB j) (show 0 ≤ 1-ε by linarith)
    nlinarith only [hp]
  have hh : 18*(B j+4*(B j)*ε)^2*(4*(B j)*ε) ≤ 1800*(B j)^3*ε := by
    calc
      _ ≤ 18*(5*(B j))^2*(4*(B j)*ε) := by gcongr
      _ = _ := by ring
  have hD : D.det = 0 := by
    by_contra hn
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hrD
    omega
  have hker := fullW_pencil_kernel_stability w D (4 * B j * ε) hδ hD hnear
  have hb2 : ‖w 0‖^2 ≤ 32*(B j)^2*ε := by
    calc
      _ ≤ 4*(‖w 0‖+‖w 1‖)*(4*B j*ε) := hker
      _ ≤ 4*(B j + B j)*(4*B j*ε) := by gcongr; exact hw 0; exact hw 1
      _ = _ := by ring
  exact ⟨j,(pow_le_pow_left₀ (by positivity) hj 3).trans (hminor.trans hh),
    (pow_le_pow_left₀ (by positivity) hj 2).trans hb2⟩

/-- Quantitative two-generator obstruction with separate bounds on the
effective output weights and the generator entries. -/
theorem fullW_bounded_generators_barrier
    (A G : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 2 → Fin 2 → ℂ)
    (B K : Fin 2 → ℝ) (ε : ℝ) (hB : ∀ j, 0 ≤ B j) (hK : ∀ j, 0 < K j) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (hc : ∀ i j, ‖c i j‖ ≤ B j) (hG : ∀ j u v, ‖G j u v‖ ≤ K j)
    (hr : ∀ j, (G j).rank ≤ 2)
    (ha : ∀ i, A i = c i 0 • G 0 + c i 1 • G 1)
    (he : ∀ i u v, ‖quadraticPolarization (targetW i) u v - A i u v‖ ≤ 2*ε) :
    ∃ j, (1/(4*K j))^3 ≤ 1800*(B j)^3*ε := by
  obtain ⟨j,hj,_⟩ := fullW_bounded_generators_estimates A G c B K ε hB hK hε hsmall hc hG hr ha he
  exact ⟨j,hj⟩

theorem fullW_coefficient_error (p : TupleProgram 4 2 (Fin 2)) (i : Fin 2)
    (m : Fin 4 →₀ ℕ) :
    ‖(targetW i).coeff m - (p.output i).coeff m‖ ≤
      dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p)
  by_cases hm : ∃ e : DegreeBox 4 2, boxExponent e = m
  · obtain ⟨e,rfl⟩ := hm
    have he := dist_le_pi_dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) (i,e)
    change dist ((targetW i).coeff (boxExponent e)) ((p.output i).coeff (boxExponent e)) ≤ ε at he
    rw [dist_eq_norm] at he
    exact he
  · have ht : (targetW i).coeff m = 0 := by
      by_contra h
      exact hm (supported_in_box ((targetW_homogeneous i).totalDegree_le.trans (by decide)) h)
    have hp : (p.output i).coeff m = 0 := by
      by_contra h
      exact hm (output_supported_in_box p i h)
    simp [ht,hp]

theorem fullW_polarization_error (p : TupleProgram 4 2 (Fin 2)) (i : Fin 2) (u v : Fin 4) :
    ‖quadraticPolarization (targetW i) u v - quadraticPolarization (p.output i) u v‖ ≤
      2 * dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p)
  have hb := fullW_coefficient_error p i
  by_cases huv : u = v
  · subst v
    rw [quadraticPolarization_diagonal,quadraticPolarization_diagonal,← mul_sub,norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hb (Finsupp.single u 2)) (by norm_num : 0 ≤ (2 : ℝ))
  · rw [quadraticPolarization_offDiagonal _ huv,quadraticPolarization_offDiagonal _ huv]
    have hε : 0 ≤ ε := dist_nonneg
    exact (hb _).trans (by change ε ≤ 2*ε; linarith)

/-- A uniform inverse-power bound for every actual unrestricted
two-product witness in the full degree-four coefficient sup norm. -/
theorem fullW_witness_error_lower_fourteen (p : TupleProgram 4 2 (Fin 2)) (M : ℕ) (hM : 1 ≤ M)
    (h : slotHeight p ≤ M) :
    1 / (165888 * (M : ℝ)^14) ≤
      dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p)
  have hε : 0 ≤ ε := dist_nonneg
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith
  by_cases hsmall : ε ≤ 1/4
  · let A (i : Fin 2) := quadraticPolarization (p.output i)
    let G (j : Fin 2) := quadraticPolarization (quadraticGenerators p.program j)
    let B (j : Fin 2) : ℝ := if j = 0 then M else 5*(M : ℝ)^5
    let K (j : Fin 2) : ℝ := if j = 0 then 18*(M : ℝ)^6 else 2*(M : ℝ)^2
    have hweights : ∃ c : Fin 2 → Fin 2 → ℂ,
        (∀ i j, ‖c i j‖ ≤ B j) ∧
        ∀ i, A i = c i 0 • G 0 + c i 1 • G 1 := by
      obtain ⟨prog,g⟩ := p
      cases prog with
      | push p c d =>
        cases p with
        | push p a b =>
          cases p with
          | empty =>
            let p := Program.empty.push a b
            let gamma := (c.eval p.registers).coeff 0 * d (registerSlot 0) +
              c (registerSlot 0) * (d.eval p.registers).coeff 0
            let w (i : Fin 2) : Fin 2 → ℂ :=
              ![g i (registerSlot 0), g i (registerSlot 1) + g i (registerSlot 0) * gamma]
            refine ⟨w,fun i j => ?_,fun i => ?_⟩
            · have hb := twoProduct_effective_weight_bound a b c d g i M hM h
              fin_cases j
              · exact hb.1
              · exact hb.2
            · have hq := twoProduct_quadratic_weights a b c d g i
              let P := (p.push c d)
              have hhom (j : Fin 2) : (quadraticGenerators P j).IsHomogeneous 2 := by
                obtain ⟨L,R,hL,hR,he⟩ := quadraticGenerators_factor P j
                rw [he]
                exact hL.mul hR
              change polarization (homogeneousComponent 2 ((g i).eval P.registers)) =
                w i 0 • polarization (homogeneousComponent 2 (quadraticGenerators P 0)) +
                w i 1 • polarization (homogeneousComponent 2 (quadraticGenerators P 1))
              change homogeneousComponent 2 ((g i).eval P.registers) =
                C (w i 0) * quadraticGenerators P 0 + C (w i 1) * quadraticGenerators P 1 at hq
              rw [hq,map_add,← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,
                homogeneousComponent_eq_self (hhom 0),homogeneousComponent_eq_self (hhom 1)]
    obtain ⟨c,hc,ha⟩ := hweights
    have hB (j : Fin 2) : 0 ≤ B j := by unfold B; split <;> positivity
    have hK (j : Fin 2) : 0 < K j := by unfold K; split <;> positivity
    obtain ⟨j,_,hb⟩ := fullW_bounded_generators_estimates A G c B K ε
      hB hK hε hsmall hc (twoProduct_generator_bound p M hM h)
      (one_generator_rank p.program) ha (fullW_polarization_error p)
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at hb
    change 1 / (165888 * (M : ℝ)^14) ≤ ε
    rw [div_le_iff₀ (by positivity)]
    have hfactor : 32*(B j)^2*ε*(4*K j)^2 ≤ (165888 * (M : ℝ)^14) * ε := by
      fin_cases j
      · change 32*(M : ℝ)^2*ε*(4*(18*(M : ℝ)^6))^2 ≤ _
        ring_nf
        exact le_rfl
      · change 32*(5*(M : ℝ)^5)^2*ε*(4*(2*(M : ℝ)^2))^2 ≤ _
        have hn : 0 ≤ (M : ℝ)^14*ε := by positivity
        nlinarith only [hn]
    rw [mul_comm ε]
    exact hb.trans hfactor
  · change 1 / (165888 * (M : ℝ)^14) ≤ ε
    have hden : 4 ≤ 165888 * (M : ℝ)^14 := by
      have hpow : 1 ≤ (M : ℝ)^14 := one_le_pow₀ hm
      linarith
    exact (one_div_le_one_div_of_le (by norm_num) hden).trans (le_of_lt (lt_of_not_ge hsmall))

/-- A uniform inverse-power bound for every actual unrestricted
two-product witness in the full degree-four coefficient sup norm. -/
theorem fullW_witness_error_lower (p : TupleProgram 4 2 (Fin 2)) (M : ℕ) (hM : 1 ≤ M)
    (h : slotHeight p ≤ M) :
    1 / (671846400 * (M : ℝ)^21) ≤
      dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hden : 165888 * (M : ℝ)^14 ≤ 671846400 * (M : ℝ)^21 := by
    rw [show (21 : ℕ) = 14+7 by decide,pow_add]
    have hp : 1 ≤ (M : ℝ)^7 := one_le_pow₀ hm
    calc
      _ ≤ 671846400 * (M : ℝ)^14 := by gcongr; norm_num
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (M : ℝ)^14 by positivity) (sub_nonneg.mpr hp)]
  exact (one_div_le_one_div_of_le (by positivity) hden).trans
    (fullW_witness_error_lower_fourteen p M hM h)

theorem fullW_boundedSlotError_lower_fourteen (M : ℕ) (hM : 1 ≤ M) :
    1 / (165888 * (M : ℝ)^14) ≤
      boundedSlotError M (BilinearTensor.encodeTensor 2 BilinearTensor.W) := by
  obtain ⟨p,hp,he⟩ := boundedSlotError_attained M (BilinearTensor.encodeTensor 2 BilinearTensor.W)
  rw [he]
  exact fullW_witness_error_lower_fourteen p M hM hp

theorem fullW_boundedSlotError_lower (M : ℕ) (hM : 1 ≤ M) :
    1 / (671846400 * (M : ℝ)^21) ≤
      boundedSlotError M (BilinearTensor.encodeTensor 2 BilinearTensor.W) := by
  obtain ⟨p,hp,he⟩ := boundedSlotError_attained M (BilinearTensor.encodeTensor 2 BilinearTensor.W)
  rw [he]
  exact fullW_witness_error_lower p M hM hp

/-- Two unrestricted products cannot realize the full W tuple. The
observed two-dimensional pencil would have to be spanned by the two actual
quadratic generators. Every generator in that pencil lies on the rank-two
line, since each direction with a nonzero first-output weight has rank ≥ 3. -/
theorem fullW_not_two (p : TupleProgram 4 2 (Fin 2)) : p.output ≠ targetW := by
  classical
  intro hp
  let W := Submodule.span ℂ (Set.range targetW)
  let G := Submodule.span ℂ (Set.range (quadraticGenerators p.program))
  have hle : W ≤ G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := quadratic_output_sum p i
    rw [hp, homogeneousComponent_eq_self (targetW_homogeneous i)] at hc
    exact hc ▸ G.sum_mem (fun j _ => G.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
  let _ : Module.Finite ℂ G := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hW : Module.finrank ℂ W = 2 := by
    simpa [W] using finrank_span_eq_card targetW_independent
  have hG : Module.finrank ℂ G ≤ 2 := by
    change (Set.range (quadraticGenerators p.program)).finrank ℂ ≤ 2
    exact (finrank_range_le_card (R := ℂ) (quadraticGenerators p.program)).trans (by simp)
  have he : W = G := Submodule.eq_of_le_of_finrank_le hle (hG.trans hW.ge)
  have hline (j : Fin 2) :
      (quadraticGenerators p.program j).coeff (BilinearTensor.crossExponent (m := 2) (n := 2) 0 1) = 0 := by
    have hj : quadraticGenerators p.program j ∈ W := by
      rw [he]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hj
    have hzero : w 0 = 0 := by
      by_contra hn
      have hr := pencil_rank w hn
      rw [hw] at hr
      have hh := one_generator_rank p.program j
      omega
    rw [← hw]
    have hc : (targetW 1).coeff (BilinearTensor.crossExponent (m := 2) (n := 2) 0 1) = 0 := by
      rw [BilinearTensor.tensorPolynomial_mixed]
      norm_num [BilinearTensor.W]
    simp [Fin.sum_univ_two, hzero, hc]
  obtain ⟨c,hc⟩ := quadratic_output_sum p 0
  rw [hp, homogeneousComponent_eq_self (targetW_homogeneous 0)] at hc
  have hz := congrArg (lcoeff (R := ℂ) (BilinearTensor.crossExponent (m := 2) (n := 2) 0 1)) hc
  norm_num [BilinearTensor.tensorPolynomial_mixed, BilinearTensor.W, lcoeff_apply, coeff_sum,
    coeff_smul, hline] at hz

/-- Three stored products suffice and no smaller witness realizes both outputs exactly. Compare
`fullW_border_minimum` before inferring a lower bound for approximation. -/
theorem fullW_exact_minimum : IsLeast {t | targetW ∈ ExactOutput 4 t (Fin 2)} 3 := by
  constructor
  · obtain ⟨d, hd⟩ := BilinearTensor.W_cost_three
    exact ⟨d.program, funext fun i => (d.output_polynomial i).trans (by rw [hd])⟩
  · intro t ht
    by_contra hn
    obtain ⟨p,hp⟩ := exactOutput_mono 4 (Fin 2) (show t ≤ 2 by omega) ht
    exact fullW_not_two p hp

/-- Unrestricted image in a common coefficient box. Full output recovery
uses the degree bound, while the minor test only needs the quadratic slice. -/
def unrestrictedWImage (t ambient : ℕ) : Set (Fin 2 × DegreeBox 4 ambient → ℂ) :=
  Set.range (fun p : TupleProgram 4 t (Fin 2) =>
    fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e)

/-- Allowing limits in a coefficient box containing the quadratic entries reduces the minimum to
two. Closure need not supply a program at the limiting point. -/
theorem fullW_border_minimum (hbox : 2 ≤ 2 ^ ambient) :
    IsLeast {t | BilinearTensor.encodeTensor ambient BilinearTensor.W ∈
      closure (unrestrictedWImage t ambient)} 2 := by
  constructor
  · apply closure_mono (t := unrestrictedWImage 2 ambient) _
      ((BilinearTensor.separated_border_iff hbox BilinearTensor.W).mpr BilinearTensor.W_border_two)
    rintro _ ⟨p, _, rfl⟩
    exact ⟨p,rfl⟩
  · intro t ht
    by_contra hn
    have hsub : unrestrictedWImage t ambient ⊆ unrestrictedWImage 1 ambient := by
      rintro _ ⟨p,rfl⟩
      obtain ⟨q,hq⟩ := exactOutput_mono 4 (Fin 2) (show t ≤ 1 by omega) ⟨p,rfl⟩
      exact ⟨q, congrArg (fun f => fun (i,e) => coefficientsInBox (ambient := ambient) (f i) e) hq⟩
    have hb := closure_mono hsub ht
    let cols : Fin 2 → Fin 4 × Fin 4 := ![(0,3),(0,2)]
    have hzero := jointQuadratic_border_minor hbox hb id cols
    have hm : (show Matrix (Fin 2) (Fin 2) ℂ from
        fun i j => jointBoxPolarization (BilinearTensor.encodeTensor ambient BilinearTensor.W)
          i (cols j).1 (cols j).2) = 1 := by
      ext i j
      rw [show jointBoxPolarization (BilinearTensor.encodeTensor ambient BilinearTensor.W) i =
        quadraticPolarization (targetW i) from jointBoxPolarization_eq hbox targetW i]
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · change quadraticPolarization (targetW i) 0 3 = _
        rw [quadraticPolarization_offDiagonal _ (by decide)]
        change (targetW i).coeff (BilinearTensor.crossExponent (m := 2) (n := 2) 0 1) = _
        rw [BilinearTensor.tensorPolynomial_mixed]
        fin_cases i <;> norm_num [BilinearTensor.W, Matrix.one_apply]
      · change quadraticPolarization (targetW i) 0 2 = _
        rw [quadraticPolarization_offDiagonal _ (by decide)]
        change (targetW i).coeff (BilinearTensor.crossExponent (m := 2) (n := 2) 0 0) = _
        rw [BilinearTensor.tensorPolynomial_mixed]
        fin_cases i <;> norm_num [BilinearTensor.W, Matrix.one_apply]
    change (show Matrix (Fin 2) (Fin 2) ℂ from fun i j =>
      jointBoxPolarization (BilinearTensor.encodeTensor ambient BilinearTensor.W)
        i (cols j).1 (cols j).2).det = 0 at hzero
    rw [hm, Matrix.det_one] at hzero
    exact one_ne_zero hzero

theorem fullW_not_exactCoordinates :
    BilinearTensor.encodeTensor 2 BilinearTensor.W ∉ exactCoordinates 4 2 (Fin 2) := by
  rintro ⟨p,hp⟩
  apply fullW_not_two p
  funext i
  have he : coefficientsInBox (ambient := 2) (p.output i) = coefficientsInBox (targetW i) :=
    funext fun e => congrFun hp (i,e)
  have ht : (targetW i).totalDegree ≤ 2 ^ (2 : ℕ) :=
    (targetW_homogeneous i).totalDegree_le.trans (by decide)
  simpa only [polynomialFromBox_coefficientsInBox (output_degree_bound p i),
    polynomialFromBox_coefficientsInBox ht] using
    congrArg polynomialFromBox he

/-- The full W is separated from each bounded two-product image by a
positive attained coefficient error. The separation can depend on height. -/
theorem fullW_boundedSlotError_pos (n : ℕ) :
    0 < boundedSlotError n (BilinearTensor.encodeTensor 2 BilinearTensor.W) :=
  boundedSlotError_pos n fullW_not_exactCoordinates

/-- The gap supplies a concrete escape point in the genuine fixed
two-product slot chart, with the full degree-four coefficient box. -/
theorem fullW_slotEscape :
    BilinearTensor.encodeTensor 2 BilinearTensor.W ∈
      CRT.Escape.locus (@coordinates 4 2 (Fin 2)) slotHeight :=
  border_mem_slotEscape ((fullW_border_minimum (by decide : 2 ≤ 2 ^ (2 : ℕ))).1)
    fullW_not_exactCoordinates

/-- The two centered products balance the operand and readout scales. -/
def centeredW (M h : ℂ) : BilinearTensor.Decomposition 2 2 2 2 :=
  let u (s i : Fin 2) := if i = 0 then M else if s = 0 then M*h else -(M*h)
  ⟨u, u, fun a s => if a = 0 then (if s = 0 then M else -M) else M*h⟩

theorem centeredW_tensor (M h : ℂ) (hh : 2 * M^3 * h = 1) (a i j : Fin 2) :
    (centeredW M h).tensor a i j =
      BilinearTensor.W a i j + if a = 1 ∧ i = 1 ∧ j = 1 then h^2 else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [centeredW, BilinearTensor.Decomposition.tensor, BilinearTensor.W, Fin.sum_univ_two] <;>
    first | (linear_combination (norm := ring_nf) hh; done) |
      (linear_combination (norm := ring_nf) -hh; done) |
      (linear_combination (norm := ring_nf) (h^2 - 1) * hh; done) |
      linear_combination h^2 * hh

theorem centeredW_slotHeight (M h : ℂ) (n : ℕ) (hM : ‖M‖ ≤ (n : ℝ))
    (hMh : ‖M*h‖ ≤ (n : ℝ)) : slotHeight (centeredW M h).program ≤ n := by
  refine (slotHeight_le_iff _ _).2 ?_
  rintro (⟨j,b,k⟩ | ⟨a,k⟩)
  · fin_cases j <;> cases b <;> fin_cases k <;>
      first | exact hM | exact hMh | exact (norm_neg (M*h)).trans_le hMh |
        exact (norm_zero (E := ℂ)).trans_le (Nat.cast_nonneg n)
  · fin_cases a <;> fin_cases k <;>
      first | exact hM | exact hMh | exact (norm_neg M).trans_le hM |
        exact (norm_zero (E := ℂ)).trans_le (Nat.cast_nonneg n)

theorem centeredW_error (M h : ℂ) (hh : 2 * M^3 * h = 1) (n : ℕ)
    (hM : ‖M‖ ≤ (n : ℝ)) (hMh : ‖M*h‖ ≤ (n : ℝ)) :
    boundedSlotError n (BilinearTensor.encodeTensor 2 BilinearTensor.W) ≤ ‖h‖^2 := by
  apply (boundedSlotError_le_iff _ _ _).2
  refine ⟨(centeredW M h).program, centeredW_slotHeight M h n hM hMh, ?_⟩
  apply (dist_pi_le_iff (sq_nonneg _)).2
  rintro ⟨a,e⟩
  rw [dist_comm, dist_eq_norm]
  change ‖((centeredW M h).program.output a).coeff (boxExponent e) -
    (BilinearTensor.tensorPolynomial BilinearTensor.W a).coeff (boxExponent e)‖ ≤ _
  rw [BilinearTensor.Decomposition.output_polynomial]
  have coeff_difference (p q : Polynomials 4) :
      p.coeff (boxExponent e) - q.coeff (boxExponent e) = (p - q).coeff (boxExponent e) :=
    (map_sub (lcoeff (R := ℂ) (boxExponent e)) p q).symm
  rw [coeff_difference]
  have hor : BilinearTensor.tensorPolynomial (centeredW M h).tensor a -
      BilinearTensor.tensorPolynomial BilinearTensor.W a =
      if a = 1 then monomial (BilinearTensor.crossExponent (1 : Fin 2) (1 : Fin 2)) (h^2) else 0 := by
    simp only [BilinearTensor.tensorPolynomial, centeredW_tensor M h hh, Fin.sum_univ_two,
      map_add, apply_ite, map_zero]
    fin_cases a <;> norm_num
  rw [hor]
  split
  · rw [coeff_monomial]
    split <;> simp
  · simp

theorem fullW_boundedSlotError_le (n : ℕ) (hn : 1 ≤ n) :
    boundedSlotError n (BilinearTensor.encodeTensor 2 BilinearTensor.W) ≤
      1 / (4 * (n : ℝ)^6) := by
  let R : ℝ := n
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hn
  have hp : 0 < R := by linarith
  let d : ℝ := 1 / (2*R^3)
  have hd : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    rw [show d = 1 / (2*R^3) from rfl, div_le_iff₀ (by positivity)]
    have hcube : 1 ≤ R^3 := one_le_pow₀ hR
    linarith
  have hh : 2 * R^3 * d = 1 := by
    dsimp [d]
    field_simp
  have hb := centeredW_error (R : ℂ) (d : ℂ) (by exact_mod_cast hh) n
    (by simp [R])
    (by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hp.le hd)]
      exact mul_le_of_le_one_right hp.le hd1)
  calc
    _ ≤ ‖(d : ℂ)‖^2 := hb
    _ = _ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hd]
      dsimp [d,R]
      ring

/-- The propagation from the older quadratic register to the newer one
does not change the determinant of the two effective readout weights. -/
theorem twoProduct_readout_determinant (a b e f μ : ℂ) :
    (show Matrix (Fin 2) (Fin 2) ℂ from !![a+b*μ,b;e+f*μ,f]).det =
      (show Matrix (Fin 2) (Fin 2) ℂ from !![a,b;e,f]).det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  change (a+b*μ)*f-b*(e+f*μ) = a*f-b*e
  ring

theorem homogeneous_three_mul (a b : Polynomials r) :
    homogeneousComponent 3 (a*b) =
      homogeneousComponent 0 a * homogeneousComponent 3 b +
      homogeneousComponent 1 a * homogeneousComponent 2 b +
      homogeneousComponent 2 a * homogeneousComponent 1 b +
      homogeneousComponent 3 a * homogeneousComponent 0 b := by
  induction a using MvPolynomial.induction_on' with
  | add a a' ha ha' =>
    simp only [add_mul,map_add,ha,ha']
    ring
  | monomial d c =>
    induction b using MvPolynomial.induction_on' with
    | add b b' hb hb' =>
      simp only [mul_add,map_add,hb,hb']
      ring
    | monomial e k =>
      rw [monomial_mul_monomial]
      simp only [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial k rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial (c*k) rfl), map_add Finsupp.degree]
      split_ifs <;> first | omega | simp [monomial_mul_monomial]

theorem affine_cubic (f : AffineForm r t) (v : Fin t → Polynomials r) :
    homogeneousComponent 3 (f.eval v) =
      ∑ j, C (f (registerSlot j)) * homogeneousComponent 3 (v j) := by
  rw [← evaluateForm_baseline, evaluateForm_slots]
  simp only [map_add,map_sum,homogeneousComponent_C_mul]
  have hc (z : ℂ) : homogeneousComponent 3 (C z : Polynomials r) = 0 := by
    rw [homogeneousComponent_of_mem (isHomogeneous_C _ _)]
    norm_num
  have hx (j : Fin r) : homogeneousComponent 3 (X j : Polynomials r) = 0 := by
    rw [homogeneousComponent_of_mem (isHomogeneous_X ℂ j)]
    norm_num
  simp [hc,hx]

/-- The cubic part of each full output has a single source: the newest
register's product of an inherited quadratic term with a linear term. -/
theorem twoProduct_cubic_output (a b : AffineForm r 0) (c d : AffineForm r 1)
    (g : ι → AffineForm r 2) (i : ι) :
    let p := Program.empty.push a b
    let q : TupleProgram r 2 ι := ⟨p.push c d,g⟩
    let A := homogeneousComponent 2 (p.registers 0)
    let U := homogeneousComponent 1 (c.eval p.registers)
    let V := homogeneousComponent 1 (d.eval p.registers)
    homogeneousComponent 3 (q.output i) =
      C (g i (registerSlot 0)) * A *
        (C (c (registerSlot 0)) * V + C (d (registerSlot 0)) * U) := by
  let p := Program.empty.push a b
  change homogeneousComponent 3 ((g i).eval (p.push c d).registers) = _
  have hc : homogeneousComponent 3 (c.eval p.registers) = 0 :=
    homogeneousComponent_eq_zero _ _ ((p.output_degree_le c).trans_lt (by decide))
  have hd : homogeneousComponent 3 (d.eval p.registers) = 0 :=
    homogeneousComponent_eq_zero _ _ ((p.output_degree_le d).trans_lt (by decide))
  have hp : homogeneousComponent 3 (p.registers 0) = 0 :=
    homogeneousComponent_eq_zero _ _ ((p.register_degree_le 0).trans_lt (by decide))
  rw [affine_cubic,Fin.sum_univ_two]
  change C (g i (registerSlot 0)) * homogeneousComponent 3 (c.eval p.registers*d.eval p.registers) +
    C (g i (registerSlot 1)) * homogeneousComponent 3 (p.registers 0) = _
  rw [hp,homogeneous_three_mul,hc,hd,affine_quadratic c,affine_quadratic d,
    Fin.sum_univ_one,Fin.sum_univ_one]
  dsimp
  ring
end

end Incidence.ProductWitnessTangent
