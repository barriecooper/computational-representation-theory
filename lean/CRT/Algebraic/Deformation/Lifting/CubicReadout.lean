module

public import CRT.Algebraic.Deformation.Lifting.GateCoordinates

/-!
Convert the full coefficient box to finitely many linear measurements. The cubic measurements
use inclusion-exclusion on three unit inputs, allowing repetitions.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent MELMultivariateFiltration ProjectiveProductPrograms
open scoped Matrix
noncomputable section

def atVector (x : Fin r → ℂ) : Polynomials r →ₗ[ℂ] ℂ where
  toFun := eval x
  map_add' := map_add _
  map_smul' _ _ := by simp [smul_eq_C_mul]

def third (i j k : Fin r) : Polynomials r →ₗ[ℂ] ℂ :=
  let x := Pi.single i (1 : ℂ)
  let y := Pi.single j (1 : ℂ)
  let z := Pi.single k (1 : ℂ)
  atVector (x+y+z) - atVector (x+y) - atVector (x+z) - atVector (y+z) +
    atVector x + atVector y + atVector z

private theorem triple_eval (Q : Polynomials r) (hq : Q.IsHomogeneous 2)
    (x y z : Fin r → ℂ) :
    eval (x+y+z) Q = eval (x+y) Q + eval (x+z) Q + eval (y+z) Q -
      eval x Q - eval y Q - eval z Q := by
  rw [← matrixQuadratic_polarization hq]
  simp only [matrixQuadratic,LinearMap.coe_mk,AddHom.coe_mk,map_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_eq_C_mul,map_mul,eval_C,eval_X,Pi.add_apply]
  ring

theorem third_mul (f Q : Polynomials r) (hf : f.IsHomogeneous 1) (hq : Q.IsHomogeneous 2)
    (i j k : Fin r) :
    third i j k (f*Q) =
      eval (Pi.single i 1) f * polarization Q j k +
      eval (Pi.single j 1) f * polarization Q i k +
      eval (Pi.single k 1) f * polarization Q i j := by
  have hz : eval 0 Q = 0 := by
    have h := triple_eval Q hq 0 0 0
    simp only [add_zero] at h
    linear_combination h
  simp only [third,LinearMap.add_apply,LinearMap.sub_apply,atVector,LinearMap.coe_mk,
    AddHom.coe_mk,map_mul,eval_linear_add hf,polarization,polarMatrix,hz]
  rw [triple_eval Q hq]
  ring

def err (p : TupleProgram (n+n) n (Fin n)) :=
  dist (encodeTensor n (truncatedTensor n)) (coordinates p)

theorem functional_cost {ι : Type} [Fintype ι] (n : ℕ) (hn : 2 ≤ n)
    (F : ι → Polynomials (n+n) →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : TupleProgram (n+n) n (Fin n)) i j,
      ‖F j (truncatedOutput n i - p.output i)‖ ≤ C*err p := by
  let W (j : ι) (e : DegreeBox (n+n) n) := F j (monomial (boxExponent e) 1)
  refine ⟨∑ e, ‖fun j => W j e‖,by positivity,fun p i j => ?_⟩
  have hf : (truncatedOutput n i).totalDegree ≤ 2^n :=
    (truncatedOutput_homogeneous n i).totalDegree_le.trans (le_self_pow (by omega) (by omega))
  rw [← polynomialFromBox_coefficientsInBox hf,← polynomialFromBox_coefficientsInBox (output_degree_bound p i),
    polynomialFromBox,polynomialFromBox,← Finset.sum_sub_distrib,map_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e _
  have hh := dist_le_pi_dist (encodeTensor n (truncatedTensor n)) (coordinates p) (i,e)
  change dist ((truncatedOutput n i).coeff (boxExponent e)) ((p.output i).coeff (boxExponent e)) ≤ err p at hh
  rw [dist_eq_norm] at hh
  let a := coefficientsInBox (truncatedOutput n i) e - coefficientsInBox (p.output i) e
  rw [← map_sub,show monomial (boxExponent e) a = a • monomial (boxExponent e) (1 : ℂ) by
    rw [← map_smul,smul_eq_mul,mul_one],map_smul,norm_smul,mul_comm]
  exact mul_le_mul (norm_le_pi_norm (fun j => W j e) j) hh (norm_nonneg _) (norm_nonneg _)

def observed (p : TupleProgram (n+n) n (Fin n)) (w : Fin n → ℂ) :=
  (polarization (part p 2 w)).submatrix finSumFinEquiv finSumFinEquiv

def slopes (n : ℕ) (f : Polynomials (n+n)) (i : Blocks n) := linearPart f (finSumFinEquiv i)

theorem observed_error (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    (w : Fin n → ℂ) (i j : Blocks n) :
    ‖truncatedDilation w i j - observed p w i j‖ ≤ 2*n*err p*‖w‖ := by
  rw [truncatedDilation_as_sum]
  simp only [observed,part,combination,map_sum,map_smul,Matrix.submatrix_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, ‖w‖*(2*err p) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm w a) (truncated_polar_error n hn p a _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem raw_invertible (hn : 2 ≤ n) (p : TupleProgram (n+n) n (Fin n))
    {M : ℕ} (hs : slotHeight p ≤ M) (he : 2*n*err p < 1) : IsUnit (raw p).det := by
  let x := Fin.castAdd n (⟨0,by omega⟩ : Fin n)
  let y := Fin.natAdd n (m := n)
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => quadraticPolarization (p.program.registers i) x (y j)
  have hd : (raw p * H).det ≠ 0 := by
    intro hz
    obtain ⟨w,hw,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hh := norm_near_identity_mulVec (raw p * H) w (2*err p)
      (by unfold err; positivity) (by
        intro i j
        have hp := truncated_polar_error n hn p i x (y j)
        have ht := congrFun (congrFun (truncated_polar_blocks i) (.inl ⟨0,by omega⟩)) (.inr j)
        change quadraticPolarization (truncatedOutput n i) x (y j) = truncatedTensor n i ⟨0,by omega⟩ j at ht
        rw [ht,quadraticPolarization,(raw_operands p hs i).quadratic] at hp
        rw [Matrix.mul_apply]
        simpa [combination,Matrix.sum_apply,Matrix.mul_apply,truncatedTensor,Matrix.one_apply,
          H,quadraticPolarization,Fin.ext_iff,eq_comm,err] using hp)
    rw [hzero,sub_zero] at hh
    linarith only [hh,mul_lt_mul_of_pos_right he (norm_pos_iff.mpr hw)]
  rw [Matrix.det_mul,mul_ne_zero_iff] at hd
  exact isUnit_iff_ne_zero.mpr hd.1

theorem errors (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℝ, 2*n ≤ K ∧ ∀ p : TupleProgram (n+n) n (Fin n),
      (∀ i, ‖(p.output i).coeff 0‖ ≤ K*err p) ∧
      (∀ i j, ‖linearPart (p.output i) j‖ ≤ K*err p) ∧
      (∀ a i j k, ‖third i j k (part p 3 a)‖ ≤ K*err p*‖a‖) := by
  obtain ⟨C,hC,hc⟩ := functional_cost n hn (fun _ : Unit =>
    (atVector 0).comp (homogeneousComponent 0))
  obtain ⟨D,hD,hd⟩ := functional_cost n hn (fun j => (atVector (Pi.single j 1)).comp (homogeneousComponent 1))
  obtain ⟨E,hE,he⟩ := functional_cost n hn (fun j : Fin (n+n) × Fin (n+n) × Fin (n+n) =>
    (third j.1 j.2.1 j.2.2).comp (homogeneousComponent 3))
  let K := 2*(n:ℝ)+C+D+n*E
  have hnE : 0 ≤ (n:ℝ)*E := by positivity
  refine ⟨K,by unfold K; linarith,fun p => ?_⟩
  have hp : 0 ≤ err p := dist_nonneg
  refine ⟨fun i => ?_,fun i j => ?_,fun a i j k => ?_⟩
  · have h := hc p i ()
    simp only [LinearMap.comp_apply,map_sub,homogeneousComponent_of_mem
      (truncatedOutput_homogeneous n i)] at h
    apply le_trans _ (mul_le_mul_of_nonneg_right (show C ≤ K by unfold K; linarith) hp)
    simpa [atVector,homogeneousComponent_zero] using h
  · have h := hd p i j
    simp only [LinearMap.comp_apply,map_sub,homogeneousComponent_of_mem
      (truncatedOutput_homogeneous n i)] at h
    apply le_trans _ (mul_le_mul_of_nonneg_right (show D ≤ K by unfold K; linarith) hp)
    simpa [linearPart,atVector] using h
  · have h (l) : ‖third i j k (homogeneousComponent 3 (p.output l))‖ ≤ E*err p := by
      have ht := he p l (i,j,k)
      simp only [LinearMap.comp_apply,map_sub,homogeneousComponent_of_mem
        (truncatedOutput_homogeneous n l)] at ht
      simpa using ht
    simp only [part,combination,map_sum,map_smul]
    apply (comb_bound a _ h).trans
    calc
      _ = (n:ℝ)*E*err p*‖a‖ := by ring
      _ ≤ _ := by gcongr; unfold K; linarith

theorem part_homogeneous (p : TupleProgram (n+n) n (Fin n)) (a : Fin n → ℂ) :
    (part p 2 a).IsHomogeneous 2 :=
  (homogeneousSubmodule _ _ _).sum_mem fun _ _ => (homogeneousSubmodule _ _ _).smul_mem _
    (homogeneousComponent_isHomogeneous _ _)

theorem measured_term (p : TupleProgram (n+n) n (Fin n)) (a : Fin n → ℂ)
    (f : Polynomials (n+n)) (i j k : Blocks n) :
    third (finSumFinEquiv i) (finSumFinEquiv j) (finSumFinEquiv k)
      (homogeneousComponent 1 f * part p 2 a) = polarTerm (slopes n f) (observed p a) i j k :=
  third_mul _ _ (homogeneousComponent_isHomogeneous _ _) (part_homogeneous p a) _ _ _

theorem observe_rank (p : TupleProgram (n+n) n (Fin n)) (a : Fin n → ℂ)
    (f g : Polynomials (n+n))
    (h : part p 2 a = homogeneousComponent 1 f * homogeneousComponent 1 g) :
    (observed p a).rank ≤ 2 ∧ ∀ i j, observed p a i j =
      slopes n f i * slopes n g j + slopes n g i * slopes n f j := by
  have hf := homogeneousComponent_isHomogeneous 1 f
  have hg := homogeneousComponent_isHomogeneous 1 g
  unfold observed
  rw [h]
  refine ⟨(Matrix.rank_submatrix_le _ _ _).trans ?_,fun i j => polarization_mul_linear hf hg _ _⟩
  have hprod := hf.mul hg
  obtain ⟨q,hq⟩ := quadratic_output_of_factors hprod.totalDegree_le
    (fun _ : Fin 1 => homogeneousComponent 1 f) (fun _ : Fin 1 => homogeneousComponent 1 g)
    (fun _ => hf) (fun _ => hg) (by rw [homogeneousComponent_eq_self hprod,Fin.sum_univ_one])
  simpa [hq,quadraticPolarization,homogeneousComponent_eq_self hprod] using quadraticPolarization_rank_le q ()

theorem slopes_nonzero (hn : 0 < n) (a : Fin n → ℂ) (ha : a ≠ 0)
    (L R : Blocks n → ℂ) {δ : ℝ} (hd : δ < 1)
    (h : ∀ i j, ‖truncatedDilation a i j - (L i*R j + R i*L j)‖ ≤ δ*‖a‖) :
    0 < ‖L‖ ∧ 0 < ‖R‖ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,hi⟩ := attained_coordinate a
  let o : Fin n := ⟨0,hn⟩
  have hx : truncatedDilation a (.inl o) (.inr i) = a i := by
    change truncatedWeight a (0+i.val) = _
    simp [truncatedWeight]
  have hh := h (.inl o) (.inr i)
  rw [hx] at hh
  have ht := mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr ha)
  rw [one_mul] at ht
  constructor <;> apply norm_pos_iff.mpr <;> intro he <;> simp [he,hi] at hh <;> exact ht.not_ge hh

end
end Incidence.BilinearTensor
