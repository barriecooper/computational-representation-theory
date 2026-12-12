module

public import CRT.Algebraic.Deformation.Lifting.JointQuadraticResources

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

noncomputable section

abbrev targetW : Fin 2 → Polynomials 4 := BilinearTensor.tensorPolynomial BilinearTensor.W

private theorem targetW_formula :
    targetW 0 = (X 0 : Polynomials 4) * X 3 + X 1 * X 2 ∧
    targetW 1 = (X 0 : Polynomials 4) * X 2 := by
  constructor <;>
    norm_num [BilinearTensor.tensorPolynomial, BilinearTensor.crossExponent, BilinearTensor.W,
      Fin.sum_univ_two, X, monomial_mul_monomial]

private theorem targetW_homogeneous (i : Fin 2) : (targetW i).IsHomogeneous 2 := by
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

private theorem pencil_rank (w : Fin 2 → ℂ) (hw : w 0 ≠ 0) :
    3 ≤ (quadraticPolarization (∑ i, w i • targetW i)).rank := by
  let rows : Fin 3 → Fin 4 := ![0,1,3]
  let cols : Fin 3 → Fin 4 := ![0,2,3]
  let M := (quadraticPolarization (∑ i, w i • targetW i)).submatrix rows cols
  have hM : M = !![0, w 1, w 0; 0, w 0, 0; w 0, 0, 0] := by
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
  have hd : M.det ≠ 0 := by
    rw [hM, Matrix.det_fin_three]
    simp [hw]
  have hr := Matrix.rank_submatrix_le (quadraticPolarization (∑ i, w i • targetW i)) rows cols
  change M.rank ≤ _ at hr
  simpa [Matrix.rank_of_det_ne_zero hd] using hr

private theorem one_generator_rank (p : Program 4 t) (j : Fin t) :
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

/-- The gap supplies a concrete escape point in the genuine fixed
two-product slot chart, with the full degree-four coefficient box. -/
theorem fullW_slotEscape :
    BilinearTensor.encodeTensor 2 BilinearTensor.W ∈
      CRT.Escape.locus (@coordinates 4 2 (Fin 2)) slotHeight := by
  apply border_mem_slotEscape ((fullW_border_minimum (by decide : 2 ≤ 2 ^ (2 : ℕ))).1)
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

end

end Incidence.ProductWitnessTangent
