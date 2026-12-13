module

public import CRT.Algebraic.Deformation.Lifting.SequentialWeights

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix

/-- Parallel syntax permits constants and arbitrary input coefficients in
each operand. Every earlier-register operand slot is zero. -/
def ParallelOperands : {s : ℕ} → Program r s → Prop
  | _, .empty => True
  | _, .push p l h => ParallelOperands p ∧
      ∀ j, l (registerSlot j) = 0 ∧ h (registerSlot j) = 0

def IsParallel (p : TupleProgram r t ι) : Prop := ParallelOperands p.program

theorem parallel_of_separated_operands (p : Program (m+n) t)
    (h : BilinearTensor.SeparatedOperands p) : ParallelOperands p := by
  induction p with
  | empty => trivial
  | push p l r ih =>
    exact ⟨ih h.1, fun j => ⟨h.2.1.2.2 j, h.2.2.2.2 j⟩⟩

theorem isParallel_of_isSeparated (p : TupleProgram (m+n) t (Fin k))
    (h : BilinearTensor.IsSeparated p) : IsParallel p :=
  parallel_of_separated_operands _ ((BilinearTensor.isSeparated_iff_slots p).mp h).1

private theorem affine_quadratic_eq_zero (f : AffineForm r t) (v : Fin t → Polynomials r)
    (h : ∀ j, f (registerSlot j) = 0) : homogeneousComponent 2 (f.eval v) = 0 := by
  rw [affine_quadratic]
  simp [h]

theorem parallel_register_quadratic (p : Program r t) (hp : ParallelOperands p) (j : Fin t) :
    homogeneousComponent 2 (p.registers j) = quadraticGenerators p j := by
  induction p with
  | empty => exact j.elim0
  | push p l r ih =>
    refine Fin.cases ?_ (fun i => ih hp.1 i) j
    change homogeneousComponent 2 (l.eval p.registers * r.eval p.registers) = _
    rw [homogeneousComponent_two_mul, affine_quadratic_eq_zero l _ (fun i => (hp.2 i).1),
      affine_quadratic_eq_zero r _ (fun i => (hp.2 i).2)]
    simp [quadraticGenerators, Program.output]

/-- Readout weights on quadratic generators are the raw register slots. -/
theorem parallel_quadratic_output (p : TupleProgram r t ι) (hp : IsParallel p) (i : ι) :
    homogeneousComponent 2 (p.output i) =
      ∑ j, C (p.readout i (registerSlot j)) * quadraticGenerators p.program j := by
  change homogeneousComponent 2 ((p.readout i).eval p.program.registers) = _
  rw [affine_quadratic]
  simp only [parallel_register_quadratic _ hp]

private theorem parallel_generator_bound_of_slots (p : Program r t) (hp : ParallelOperands p)
    (M : ℝ) (h : ∀ i : Fin t, ∀ s,
      ‖(operands p i).1 s‖ ≤ M ∧ ‖(operands p i).2 s‖ ≤ M)
    (j : Fin t) (u v : Fin r) :
    ‖quadraticPolarization (quadraticGenerators p j) u v‖ ≤ 2*M^2 := by
  induction p with
  | empty => exact j.elim0
  | push p l r ih =>
    refine Fin.cases ?_ (fun k => ih hp.1 (fun i s => ?_) k) j
    · let A := homogeneousComponent 1 (l.eval p.registers)
      let B := homogeneousComponent 1 (r.eval p.registers)
      have hA : A.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
      have hB : B.IsHomogeneous 1 := homogeneousComponent_isHomogeneous _ _
      have hl (w : Fin _) : ‖l (inputSlot _ w)‖ ≤ M := by
        simpa only [operands,Fin.lastCases_last,Fin.val_last] using (h (Fin.last _) (inputSlot _ w)).1
      have hr (w : Fin _) : ‖r (inputSlot _ w)‖ ≤ M := by
        simpa only [operands,Fin.lastCases_last,Fin.val_last] using (h (Fin.last _) (inputSlot _ w)).2
      have ea (w : Fin _) : eval (Pi.single w 1) A = l (inputSlot _ w) := by
        dsimp [A]
        rw [affine_linear_at_unit]
        simp [fun i => (hp.2 i).1]
      have eb (w : Fin _) : eval (Pi.single w 1) B = r (inputSlot _ w) := by
        dsimp [B]
        rw [affine_linear_at_unit]
        simp [fun i => (hp.2 i).2]
      change ‖quadraticPolarization (A*B) u v‖ ≤ _
      rw [quadraticPolarization, homogeneousComponent_eq_self (hA.mul hB),
        polarization_mul_linear hA hB, ea, ea, eb, eb, pow_two]
      exact norm_two_products (hl u) (hr v) (hr u) (hl v)
    · simpa only [operands, Fin.lastCases_castSucc] using h i.castSucc s

theorem parallel_generator_bound [Fintype ι] (p : TupleProgram r t ι)
    (hp : IsParallel p) (M : ℕ) (h : slotHeight p ≤ M) (j : Fin t) (u v : Fin r) :
    ‖quadraticPolarization (quadraticGenerators p.program j) u v‖ ≤ 2*(M : ℝ)^2 := by
  apply parallel_generator_bound_of_slots _ hp
  intro i s
  exact ⟨(slotHeight_le_iff p M).1 h (.inl ⟨i, false, s⟩),
    (slotHeight_le_iff p M).1 h (.inl ⟨i, true, s⟩)⟩

/-- At two parallel products the W exponent is six, including programs
with mixed input operands and affine readouts. -/
theorem parallelW_witness_error_lower (p : TupleProgram 4 2 (Fin 2)) (hp : IsParallel p)
    (M : ℕ) (hM : 1 ≤ M) (h : slotHeight p ≤ M) :
    1 / (2048 * (M : ℝ)^6) ≤
      dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p) := by
  let ε := dist (BilinearTensor.encodeTensor 2 BilinearTensor.W) (coordinates p)
  have hε : 0 ≤ ε := dist_nonneg
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  by_cases hsmall : ε ≤ 1/4
  · let A (i : Fin 2) := quadraticPolarization (p.output i)
    let G (j : Fin 2) := quadraticPolarization (quadraticGenerators p.program j)
    let c (i j : Fin 2) := p.readout i (registerSlot j)
    have hc (i j : Fin 2) : ‖c i j‖ ≤ (M : ℝ) :=
      (slotHeight_le_iff p M).1 h (.inr (i,registerSlot j))
    have ha (i : Fin 2) : A i = c i 0 • G 0 + c i 1 • G 1 := by
      have hhom (j : Fin 2) : (quadraticGenerators p.program j).IsHomogeneous 2 := by
        obtain ⟨L,R,hL,hR,he⟩ := quadraticGenerators_factor p.program j
        rw [he]
        exact hL.mul hR
      change polarization (homogeneousComponent 2 (p.output i)) = _
      rw [parallel_quadratic_output p hp, Fin.sum_univ_two, map_add, ← smul_eq_C_mul,
        ← smul_eq_C_mul, map_smul, map_smul]
      simp only [G, quadraticPolarization, homogeneousComponent_eq_self (hhom _)]
      rfl
    obtain ⟨_,_,hb⟩ := fullW_bounded_generators_estimates A G c (fun _ => M)
      (fun _ => 2*(M : ℝ)^2) ε (fun _ => by positivity) (fun _ => by positivity)
      hε hsmall hc (parallel_generator_bound p hp M h)
      (one_generator_rank p.program) ha (fullW_polarization_error p)
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at hb
    change 1 / (2048 * (M : ℝ)^6) ≤ ε
    rw [div_le_iff₀ (by positivity)]
    convert hb using 1
    ring
  · have hpow : 1 ≤ (M : ℝ)^6 := one_le_pow₀ hm
    exact (one_div_le_one_div_of_le (by norm_num) (show 4 ≤ 2048 * (M : ℝ)^6 by linarith)).trans
      (le_of_lt (lt_of_not_ge hsmall))

end Incidence.ProductWitnessTangent

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms

/-- The balanced wrapped family is parallel in the ambient slot syntax. -/
theorem truncated_balanced_isParallel (n ambient M : ℕ) (hn : 0 < n) (hM : 1 ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hb : 1 ≤ (M : ℝ)^3 * ρ^(n-1)) :
    ∃ p : TupleProgram (n+n) n (Fin n), IsParallel p ∧ slotHeight p ≤ M ∧
      dist (encodeTensor ambient (truncatedTensor n))
        (fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e) ≤ ρ^n := by
  obtain ⟨p, hp, hheight, herr⟩ := truncated_balanced_parallel n ambient M hn hM ρ hρ hρ₁ hb
  exact ⟨p, isParallel_of_isSeparated p hp, hheight, herr⟩

end Incidence.BilinearTensor
namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix

private theorem norm_near_identity_mulVec (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ∀ i j, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j-H i j‖ ≤ δ) :
    ‖v - H *ᵥ v‖ ≤ (n : ℝ)*δ*‖v‖ := by
  have hv : v - H *ᵥ v = (1-H) *ᵥ v := by rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  rw [hv]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  calc
    _ ≤ ∑ j : Fin n, ‖((1 : Matrix (Fin n) (Fin n) ℂ)-H) i j*v j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, δ*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Matrix.sub_apply]
      exact mul_le_mul (he i j) (norm_le_pi_norm _ _) (norm_nonneg _) hδ
    _ = _ := by simp; ring

private theorem truncated_polar_error (n : ℕ) (hn : 2 ≤ n)
    (p : TupleProgram (n+n) n (Fin n)) (i : Fin n) (u v : Fin (n+n)) :
    ‖quadraticPolarization (truncatedOutput n i) u v - quadraticPolarization (p.output i) u v‖ ≤
      2*dist (encodeTensor n (truncatedTensor n)) (coordinates p) := by
  let ε := dist (encodeTensor n (truncatedTensor n)) (coordinates p)
  have hb (m : Fin (n+n) →₀ ℕ) : ‖(truncatedOutput n i).coeff m - (p.output i).coeff m‖ ≤ ε := by
    by_cases hm : ∃ e : DegreeBox (n+n) n, boxExponent e = m
    · obtain ⟨e,rfl⟩ := hm
      have hh := dist_le_pi_dist (encodeTensor n (truncatedTensor n)) (coordinates p) (i,e)
      change dist ((truncatedOutput n i).coeff (boxExponent e)) ((p.output i).coeff (boxExponent e)) ≤ ε at hh
      rwa [dist_eq_norm] at hh
    · have ht : (truncatedOutput n i).coeff m = 0 := by
        by_contra h
        have hd : 2 ≤ 2^n := le_self_pow (by omega) (by omega)
        exact hm (supported_in_box ((truncatedOutput_homogeneous n i).totalDegree_le.trans hd) h)
      have hp : (p.output i).coeff m = 0 := by
        by_contra hh
        exact hm (supported_in_box (output_degree_bound p i) hh)
      simpa [ht,hp] using (show 0 ≤ ε from dist_nonneg)
  by_cases huv : u = v
  · subst v
    rw [quadraticPolarization_diagonal,quadraticPolarization_diagonal,← mul_sub,norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hb (Finsupp.single u 2)) (show 0 ≤ (2 : ℝ) by norm_num)
  · rw [quadraticPolarization_offDiagonal _ huv,quadraticPolarization_offDiagonal _ huv]
    have hε : 0 ≤ ε := dist_nonneg
    exact (hb _).trans (by change ε ≤ 2*ε; linarith)

private theorem truncatedDilation_as_sum (a : Fin n → ℂ) :
    truncatedDilation a = ∑ i, a i •
      (quadraticPolarization (truncatedOutput n i)).submatrix finSumFinEquiv finSumFinEquiv := by
  ext u v
  have he (u v : Fin n) : ∑ i, a i * truncatedTensor n i u v = truncatedHankel a u v :=
    congrFun (congrFun (mixedContraction_truncated a) u) v
  simp only [truncated_polar_blocks,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  cases u <;> cases v <;> first | exact (he _ _).symm | simp [truncatedDilation]

/-- The projection argument only needs a bound on each effective
readout weight times its own generator scale. -/
theorem truncated_weighted_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : TupleProgram (n+n) n (Fin n)) (B : ℝ), 1 ≤ B →
      ∀ (c : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℝ), (∀ j, 0 < D j) →
      (∀ j u v, ‖quadraticPolarization (quadraticGenerators p.program j) u v‖ ≤ D j) →
      (∀ i j, ‖c i j‖ * D j ≤ B) →
      (∀ i, homogeneousComponent 2 (p.output i) = ∑ j, c i j • quadraticGenerators p.program j) →
      let ε := dist (encodeTensor n (truncatedTensor n)) (coordinates p)
      1 ≤ C*B*ε^((n-1 : ℝ)/n) := by
  obtain ⟨K,δ₀,hK,hδ₀,hδ₁,hdir⟩ := truncatedHankel_last_weight n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let θ : ℝ := (n-1 : ℝ)/n
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  let η : ℝ := min (1/(4*(n : ℝ))) (δ₀/(2*(n : ℝ)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let C₁ := (n : ℝ)*2*K*(2*(n : ℝ))^θ
  let C₂ := 1/η^θ
  refine ⟨max C₁ C₂,(by exact (show 0 < C₂ by positivity).trans_le (le_max_right _ _)),?_⟩
  intro p B hB c D hd hg hc hf ε
  have hD (j) := (hd j).le
  have hε : 0 ≤ ε := dist_nonneg
  by_cases hsmall : ε ≤ η
  · have hε₁ : (n : ℝ)*(2*ε) ≤ 1/2 := by
      have hh := hsmall.trans (min_le_left (1/(4*(n : ℝ))) (δ₀/(2*(n : ℝ))))
      have hx := (le_div_iff₀ (show 0 < 4*(n : ℝ) by positivity)).mp hh
      nlinarith only [hx]
    have hε₂ : 2*(n : ℝ)*ε ≤ δ₀ := by
      have hh := hsmall.trans (min_le_right (1/(4*(n : ℝ))) (δ₀/(2*(n : ℝ))))
      have hx := (le_div_iff₀ (show 0 < 2*(n : ℝ) by positivity)).mp hh
      nlinarith only [hx]
    let ι := Fin n ⊕ Fin n
    let e : ι ≃ Fin (n+n) := finSumFinEquiv
    let F (i : Fin n) := (quadraticPolarization (p.output i)).submatrix e e
    let G (j : Fin n) := (quadraticPolarization (quadraticGenerators p.program j)).submatrix e e
    have hG (j : Fin n) : (G j).rank ≤ 2 :=
      (Matrix.rank_submatrix_le _ e e).trans (one_generator_rank p.program j)
    have hF (i : Fin n) : F i = ∑ j, c i j • G j := by
      ext u v
      change polarization (homogeneousComponent 2 (p.output i)) (e u) (e v) = _
      rw [hf,map_sum]
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,G]
      apply Finset.sum_congr rfl
      intro j _
      have hhom : (quadraticGenerators p.program j).IsHomogeneous 2 := by
        obtain ⟨L,R,hL,hR,he⟩ := quadraticGenerators_factor p.program j
        rw [he]
        exact hL.mul hR
      rw [map_smul]
      simp [quadraticPolarization,homogeneousComponent_eq_self hhom]
    let x : ι := Sum.inl ⟨0,by omega⟩
    let y (j : Fin n) : ι := Sum.inr j
    let S : Matrix (Fin n) (Fin n) ℂ := fun i j => F i x (y j)
    let H : Matrix (Fin n) (Fin n) ℂ := fun i j => G i x (y j)
    have hS : S = c*H := by
      ext i j
      have hh := congrFun (congrFun (hF i) x) (y j)
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
      exact hh
    have hSnear (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j-S i j‖ ≤ 2*ε := by
      have hh := truncated_polar_error n hn p i (e x) (e (y j))
      have ht := congrFun (congrFun (truncated_polar_blocks i) x) (y j)
      change quadraticPolarization (truncatedOutput n i) (e x) (e (y j)) = truncatedTensor n i ⟨0,by omega⟩ j at ht
      rw [ht] at hh
      simpa [S,F,truncatedTensor,Matrix.one_apply,Fin.ext_iff,eq_comm] using hh
    have hdet : S.det ≠ 0 := by
      intro hz
      obtain ⟨w,hw,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
      have hh := norm_near_identity_mulVec S w (2*ε) (by positivity) hSnear
      rw [hzero,sub_zero] at hh
      have hpos := norm_pos_iff.mpr hw
      have haux := mul_le_mul_of_nonneg_right hε₁ hpos.le
      linarith only [hh,hpos,haux]
    have hcdet : IsUnit c.det := by
      rw [hS,Matrix.det_mul,mul_ne_zero_iff] at hdet
      exact isUnit_iff_ne_zero.mpr hdet.1
    let a (j : Fin n) := c⁻¹ j
    have haG (j : Fin n) : G j = ∑ i, a j i • F i := by
      ext u v
      have hh : (fun i => F i u v) = c *ᵥ (fun j => G j u v) := by
        funext i
        have hi := congrFun (congrFun (hF i) u) v
        simpa [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hi
      have he : c⁻¹ *ᵥ (fun i => F i u v) = (fun j => G j u v) := by
        rw [hh,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hcdet,Matrix.one_mulVec]
      simpa [a,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using
        (congrFun he j).symm
    have haMax (j : Fin n) : ‖a j‖ ≤ 2*D j := by
      have hproj : Sᵀ *ᵥ a j = fun i => H j i := by
        funext i
        have hh := congrFun (congrFun (haG j) x) (y i)
        simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
        change ∑ k, F k x (y i)*a j k = H j i
        simpa only [H,mul_comm] using hh.symm
      have hh := norm_near_identity_mulVec Sᵀ (a j) (2*ε) (by positivity)
        (fun i j => by simpa [Matrix.one_apply,eq_comm] using hSnear j i)
      rw [hproj] at hh
      have htri := norm_sub_le (a j - fun i => H j i) (-(fun i => H j i))
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
      have hb : ‖(fun i => H j i : Fin n → ℂ)‖ ≤ D j :=
        (pi_norm_le_iff_of_nonneg (hD j)).2
          (fun i => hg j (e x) (e (y i)))
      linarith only [hh,htri,hb,mul_le_mul_of_nonneg_right hε₁ (norm_nonneg (a j))]
    let last : Fin n := ⟨n-1,by omega⟩
    have hw (j : Fin n) : ‖a j last‖ ≤ (2*D j)*K*((2*(n : ℝ))*ε)^θ := by
      have hdj := hd j
      by_cases hz : a j = 0
      · rw [hz]
        simpa using (show 0 ≤ (2*D j)*K*((2*(n : ℝ))*ε)^θ by positivity)
      let b : ℂ := (‖a j‖ : ℂ)⁻¹
      let w := b • a j
      have hbn : ‖b‖ = ‖a j‖⁻¹ := by simp [b]
      have hw1 : ‖w‖ = 1 := by rw [show w = b • a j from rfl,norm_smul,hbn,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have hGn : (b • G j).rank ≤ 2 := by
        rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
          (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hz)))]
        exact hG j
      have he' (u v : ι) : ‖truncatedDilation w u v - (b • G j) u v‖ ≤ 2*(n : ℝ)*ε := by
        have heval : (b • G j) u v = ∑ i, w i * F i u v := by
          rw [haG]
          simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum,w,Pi.smul_apply]
          apply Finset.sum_congr rfl
          intro i _
          simp [mul_assoc]
        rw [truncatedDilation_as_sum,heval]
        simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply]
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        calc
          _ ≤ _ := norm_sum_le _ _
          _ ≤ ∑ _ : Fin n, 1*(2*ε) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul]
            exact mul_le_mul ((norm_le_pi_norm w i).trans_eq hw1)
              (truncated_polar_error n hn p i (e u) (e v)) (norm_nonneg _) (by norm_num)
          _ = _ := by simp; ring
      have hlast := hdir w (b • G j) (2*(n : ℝ)*ε) (by positivity) hε₂ hw1 hGn he'
      change ‖b*a j last‖ ≤ K*(2*(n : ℝ)*ε)^θ at hlast
      rw [norm_mul,hbn, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr hz)] at hlast
      calc
        _ ≤ _ := hlast
        _ ≤ (K*(2*(n : ℝ)*ε)^θ)*(2*D j) :=
          mul_le_mul_of_nonneg_left (haMax j) (by positivity)
        _ = _ := by ring
    have hsumn : (∑ j, c last j * a j last) = 1 := by
      have hh := congrFun (congrFun (Matrix.mul_nonsing_inv c hcdet) last) last
      simpa [Matrix.mul_apply,a] using hh
    have hcost : 1 ≤ C₁*B*ε^θ := by
      calc
        1 = ‖(∑ j, c last j*a j last)‖ := by simp [hsumn]
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, 2*B*(K*((2*(n : ℝ))*ε)^θ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          calc
            _ ≤ ‖c last j‖ * ((2*D j)*K*((2*(n : ℝ))*ε)^θ) :=
              mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)
            _ = 2*(‖c last j‖ * D j)*(K*((2*(n : ℝ))*ε)^θ) := by ring
            _ ≤ _ := by gcongr; exact hc last j
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C₁]
          rw [Real.mul_rpow (by positivity) hε]
          ring
    exact hcost.trans (by gcongr; exact le_max_left _ _)
  · have hle := Real.rpow_le_rpow hη.le (le_of_lt (lt_of_not_ge hsmall)) hθ.le
    have hden : 0 < η^θ := by positivity
    have hlarge : 1 ≤ C₂*ε^θ := by rw [show C₂*ε^θ = ε^θ/η^θ by dsimp [C₂]; ring,le_div_iff₀ hden,one_mul]; exact hle
    calc
      1 ≤ _ := hlarge
      _ = C₂*1*ε^θ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- At the border budget, actual parallel programs require height at
least a constant times the inverse error to the power (n−1)/3n.
The equivalent inequality here avoids division at zero error. -/
theorem truncated_parallel_height_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ),
      1 ≤ M → IsParallel p → slotHeight p ≤ M →
      let ε := dist (encodeTensor n (truncatedTensor n)) (coordinates p)
      1 ≤ C*(M : ℝ)^3*ε^((n-1 : ℝ)/n) := by
  obtain ⟨C,hC,h⟩ := truncated_weighted_lower n hn
  refine ⟨C*2,by positivity,fun p M hm hp hs => ?_⟩
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (M : ℝ) := by linarith
  rw [mul_assoc C 2]
  refine h p _ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm'))
    (fun i j => p.readout i (registerSlot j)) (fun _ => 2*(M:ℝ)^2)
    (fun _ => by positivity) (parallel_generator_bound p hp M hs) ?_ ?_
  · intro i j
    have he : ‖p.readout i (registerSlot j)‖ ≤ (M:ℝ) :=
      (slotHeight_le_iff p M).mp hs (.inr (i,registerSlot j))
    exact (mul_le_mul_of_nonneg_right he (show 0 ≤ 2*(M:ℝ)^2 by positivity)).trans_eq (by ring)
  · intro i
    simpa only [smul_eq_C_mul] using parallel_quadratic_output p hp i

/-- Full coefficient-box error for unrestricted sequential programs.
No parallel hypothesis or sharpness assertion. -/
theorem truncated_sequential_height_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : TupleProgram (n+n) n (Fin n)) (M : ℕ),
      1 ≤ M → slotHeight p ≤ M →
      let ε := dist (encodeTensor n (truncatedTensor n)) (coordinates p)
      1 ≤ C*(M : ℝ)^(2^(n+1)-1)*ε^((n-1 : ℝ)/n) := by
  obtain ⟨C,hC,h⟩ := truncated_weighted_lower n hn
  have hpos (x : ℝ) (hx : 1 ≤ x) : 1 ≤ operandSize x n :=
    (envelope_le_operand hx n).1.trans (envelope_le_operand hx n).2
  refine ⟨C*operandSize 1 n,mul_pos hC (zero_lt_one.trans_le (hpos 1 le_rfl)),?_⟩
  intro p M hm hs
  obtain ⟨hg,hw⟩ := sequential_expansion p M hm hs
  have he := fun i => (hw i).1
  have hb := fun i => (hw i).2
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  rw [mul_assoc C,← operand_power]
  exact h p _ (hpos _ hm') (effectiveReadout p) (scale M n) (scale_pos hm') hg hb he

end Incidence.BilinearTensor

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms

/-- The wrapped construction gives the matching upper power with integer
height obtained by rounding up. -/
theorem truncated_parallel_height_upper (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let s : ℝ := (n-1 : ℝ)/(3*n)
    let M : ℕ := ⌈ε^(-s)⌉₊
    ∃ p : TupleProgram (n+n) n (Fin n), IsParallel p ∧ slotHeight p ≤ M ∧
      dist (encodeTensor n (truncatedTensor n)) (coordinates p) ≤ ε ∧
      (M : ℝ) < ε^(-s)+1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let s : ℝ := (n-1 : ℝ)/(3*n)
  let X := ε^(-s)
  let M := ⌈X⌉₊
  let ρ := ε^(1/(n : ℝ))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hρ₁ : ρ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by positivity)
  have hs : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have hX : 1 ≤ X := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show -s ≤ 0 by linarith)
    simpa [X] using hh
  have hM : 1 ≤ M := by exact_mod_cast hX.trans (Nat.le_ceil X)
  have hρn : ρ^n = ε := by
    dsimp [ρ]
    rw [← Real.rpow_mul_natCast hε.le]
    rw [show 1/(n : ℝ) * n = 1 by field_simp]
    simp
  have hbal : 1 ≤ (M : ℝ)^3 * ρ^(n-1) := by
    have hh : X^3 * ρ^(n-1) = 1 := by
      dsimp [X,ρ]
      rw [← Real.rpow_mul_natCast hε.le, ← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε]
      rw [show -s*((3 : ℕ) : ℝ)+1/(n : ℝ)*((n-1 : ℕ) : ℝ) = 0 by
        rw [Nat.cast_sub (show 1 ≤ n by omega)]
        dsimp [s]
        push_cast
        field_simp; ring]
      simp
    calc
      1 = _ := hh.symm
      _ ≤ _ := by gcongr; exact Nat.le_ceil X
  obtain ⟨p,hp,hh,he⟩ := truncated_balanced_isParallel n n M (by omega) hM ρ hρ hρ₁ hbal
  exact ⟨p,hp,hh,he.trans_eq hρn,Nat.ceil_lt_add_one (by positivity)⟩

end Incidence.BilinearTensor
