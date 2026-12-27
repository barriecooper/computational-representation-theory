module

public import CRT.Algebraic.Deformation.Lifting.FullWResources
public import CRT.Algebraic.Deformation.Lifting.PairedBorderDirections
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Truncated multiplication
The evaluation decomposition compiles cyclic interpolation to separated
products. Use truncated_fourier_parallel for the formal coefficient bound.
-/

@[expose] public section

namespace Incidence.BilinearTensor

open MvPolynomial ProductWitnessTangent ProjectiveProductPrograms
open scoped Matrix

/-- The first coefficients of multiplication of two independent polynomials. -/
def truncatedTensor (n : ℕ) : Tensor n n n :=
  fun i j k => if j.val+k.val = i.val then 1 else 0

/-- The full polynomial outputs before any observation discards pure terms. -/
noncomputable def truncatedOutput (n : ℕ) := tensorPolynomial (truncatedTensor n)

/-- Multiplication in the quotient by z^N - ρ^N, retaining the first n coefficients. -/
def wrappedTensor (n N : ℕ) (ρ : ℂ) : Tensor n n n :=
  fun i j k => if j.val+k.val = i.val then 1
    else if j.val+k.val = i.val+N then ρ^N else 0

/-- Primitive phase used in the actual evaluation rows. -/
noncomputable def root (N : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)

/-- The phase has exactly the prescribed order. -/
theorem root_pow_eq_one (N d : ℕ) (hN : N ≠ 0) :
    root N ^ d = 1 ↔ N ∣ d := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [root, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    have he : (d : ℂ) = (k : ℂ) * (N : ℂ) := by
      apply mul_right_cancel₀ hpi
      field_simp at hk ⊢
      linear_combination hk
    have hz : (N : ℤ) ∣ (d : ℤ) := by
      refine ⟨k,?_⟩
      rw [mul_comm]
      exact_mod_cast he
    exact_mod_cast hz
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ),?_⟩
    push_cast
    field_simp

/-- Orthogonality on the labelled cyclic grid. -/
theorem root_sum (N d : ℕ) (hN : N ≠ 0) :
    (∑ s : Fin N, (root N ^ d) ^ s.val) = if N ∣ d then (N : ℂ) else 0 := by
  classical
  by_cases hd : N ∣ d
  · simp [hd,(root_pow_eq_one N d hN).2 hd]
  · rw [ite_eq_right hd, Fin.sum_univ_eq_sum_range]
    have hp : (root N ^ d)^N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (root_pow_eq_one N N hN).2 dvd_rfl, one_pow]
    exact (mul_eq_zero.mp (by rw [mul_neg_geom_sum,hp,sub_self])).resolve_left
      (sub_ne_zero.mpr (Ne.symm (fun he => hd ((root_pow_eq_one N d hN).1 he))))

/-- Evaluation and inverse rows at radius ρ. -/
noncomputable def evaluationDecomposition (n N : ℕ) (ρ : ℂ) :
    Decomposition n n n N :=
  ⟨fun s j => ρ^j.val * root N ^ (s.val*j.val),
    fun s k => ρ^k.val * root N ^ (s.val*k.val),
    fun i s => root N ^ (s.val*(N-i.val)) / ((N : ℂ) * ρ^i.val)⟩

private theorem evaluationDecomposition_tensor (n N : ℕ) (hN : N ≠ 0) (hn : n ≤ N)
    (ρ : ℂ) (hρ : ρ ≠ 0) : (evaluationDecomposition n N ρ).tensor = wrappedTensor n N ρ := by
  classical
  let D := evaluationDecomposition n N ρ
  change D.tensor = _
  funext i j k
  have hi : i.val < N := i.isLt.trans_le hn
  have hj : j.val < N := j.isLt.trans_le hn
  have hk : k.val < N := k.isLt.trans_le hn
  let d := N-i.val+j.val+k.val
  have hd : N ∣ d ↔ j.val+k.val = i.val ∨ j.val+k.val = i.val+N := by
    constructor
    · rintro ⟨l,hl⟩
      have h₁ : 0 < d := by dsimp [d]; omega
      have h₂ : d < 3*N := by dsimp [d]; omega
      have h₃ : l = 1 ∨ l = 2 := by
        have hpos : 0 < l := by by_contra! he; rw [Nat.eq_zero_of_le_zero he,mul_zero] at hl; omega
        have hlt : l < 3 := by
          by_contra! he
          have hh := Nat.mul_le_mul_left N he
          omega
        omega
      rcases h₃ with rfl | rfl <;> simp [d] at hl <;> omega
    · rintro (he | he)
      · exact ⟨1,by dsimp [d]; omega⟩
      · exact ⟨2,by dsimp [d]; omega⟩
  have he : D.tensor i j k =
      (ρ^(j.val+k.val) / ((N : ℂ)*ρ^i.val)) *
        ∑ s : Fin N, (root N ^ d)^s.val := by
    rw [Decomposition.tensor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    dsimp [D,evaluationDecomposition]
    rw [pow_add ρ, ← pow_mul, mul_comm d s.val]
    have hp : root N ^ (s.val*d) =
        root N ^ (s.val*(N-i.val)) * root N ^ (s.val*j.val) * root N ^ (s.val*k.val) := by
      simp only [d, Nat.mul_add, pow_add]
    rw [hp]
    ring
  rw [he,root_sum _ _ hN]
  simp only [hd]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  by_cases h₁ : j.val+k.val = i.val
  · simp [wrappedTensor,h₁]
    field_simp [hρ]
  · by_cases h₂ : j.val+k.val = i.val+N
    · simp [wrappedTensor,h₂,hN,pow_add]
      field_simp [hρ]
    · simp [wrappedTensor,h₁,h₂]

theorem wrappedTensor_cost (n N : ℕ) (hN : N ≠ 0) (hn : n ≤ N)
    (ρ : ℂ) (hρ : ρ ≠ 0) : wrappedTensor n N ρ ∈ costImage n n n N :=
  ⟨evaluationDecomposition n N ρ,evaluationDecomposition_tensor n N hN hn ρ hρ⟩

theorem truncatedTensor_cost (n : ℕ) (hn : 0 < n) :
    truncatedTensor n ∈ costImage n n n (2*n-1) := by
  have he : wrappedTensor n (2*n-1) 1 = truncatedTensor n := by
    funext i j k
    have h : j.val+k.val ≠ i.val+(2*n-1) := by omega
    simp [wrappedTensor,truncatedTensor,h]
  rw [← he]
  exact wrappedTensor_cost _ _ (by omega) (by omega) 1 one_ne_zero

theorem truncated_exact_upper (n : ℕ) (hn : 0 < n) :
    truncatedOutput n ∈ ExactOutput (n+n) (2*n-1) (Fin n) := by
  obtain ⟨d,hd⟩ := truncatedTensor_cost n hn
  exact ⟨d.program,funext fun i => by rw [Decomposition.output_polynomial,hd]; rfl⟩

theorem truncated_border_upper (n ambient : ℕ) (hn : 0 < n) :
    encodeTensor ambient (truncatedTensor n) ∈
      closure (programBoxImage (n+n) n ambient (Fin n)) := by
  let curve (ρ : ℂ) := encodeTensor ambient (wrappedTensor n n ρ)
  have hcont : Continuous curve := by
    apply encodeTensor_continuous.comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    by_cases h : j.val+k.val = i.val
    · simpa only [wrappedTensor,ite_eq_left h] using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
    · by_cases he : j.val+k.val = i.val+n
      · simp only [wrappedTensor,ite_eq_right h,ite_eq_left he]
        fun_prop
      · simpa only [wrappedTensor,ite_eq_right h,ite_eq_right he] using
          (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  have hzero : 0 ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
  have hz : curve 0 = encodeTensor ambient (truncatedTensor n) := by
    change encodeTensor ambient (wrappedTensor n n 0) = _
    apply congrArg (encodeTensor ambient)
    funext i j k
    simp [wrappedTensor,truncatedTensor,zero_pow hn.ne']
  rw [← hz]
  apply closure_mono _ (hcont.continuousWithinAt.mem_closure_image hzero)
  rintro _ ⟨ρ,hρ,rfl⟩
  obtain ⟨d,hd⟩ := wrappedTensor_cost n n hn.ne' le_rfl ρ (by simpa using hρ)
  refine ⟨d.program,?_⟩
  funext ⟨i,e⟩
  change (d.program.output i).coeff (boxExponent e) =
    (tensorPolynomial (wrappedTensor n n ρ) i).coeff (boxExponent e)
  rw [Decomposition.output_polynomial,hd]

theorem truncatedOutput_homogeneous (n : ℕ) (i : Fin n) :
    (truncatedOutput n i).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.sum
  intro k _
  apply isHomogeneous_monomial
  simp [crossExponent, map_add,Finsupp.degree_single]

private theorem truncated_identity (n : ℕ) (i j : Fin (n+1)) :
    quadraticPolarization (truncatedOutput (n+1) i)
      (Fin.castAdd (n+1) 0) (Fin.natAdd (n+1) j) = (if i = j then 1 else 0) := by
  have hne : Fin.castAdd (n+1) (0 : Fin (n+1)) ≠ Fin.natAdd (n+1) j := by
    intro he
    have hf := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero] at hf
    omega
  rw [quadraticPolarization_offDiagonal _ hne]
  change (tensorPolynomial (truncatedTensor (n+1)) i).coeff (crossExponent 0 j) = _
  rw [tensorPolynomial_mixed]
  simp [truncatedTensor,Fin.ext_iff,eq_comm]

theorem truncated_border_lower (n t ambient : ℕ) (hbox : 2 ≤ 2^ambient)
    (h : encodeTensor ambient (truncatedTensor (n+1)) ∈
      closure (programBoxImage ((n+1)+(n+1)) t ambient (Fin (n+1)))) :
    n+1 ≤ t := by
  by_contra! ht
  let f : Fin (t+1) → Fin (n+1) := Fin.castLE (by omega)
  let cols (j : Fin (t+1)) : Fin ((n+1)+(n+1)) × Fin ((n+1)+(n+1)) :=
    (Fin.castAdd (n+1) (0 : Fin (n+1)),Fin.natAdd (n+1) (f j))
  have hd := jointQuadratic_border_minor hbox h f cols
  have hm : (show Matrix (Fin (t+1)) (Fin (t+1)) ℂ from fun i j =>
      jointBoxPolarization (encodeTensor ambient (truncatedTensor (n+1)))
        (f i) (cols j).1 (cols j).2) = 1 := by
    ext i j
    change jointBoxPolarization
      (fun (i,e) => coefficientsInBox (ambient := ambient) (truncatedOutput (n+1) i) e)
      (f i) (cols j).1 (cols j).2 = _
    rw [show jointBoxPolarization
        (fun (i,e) => coefficientsInBox (ambient := ambient) (truncatedOutput (n+1) i) e)
        (f i) = quadraticPolarization (truncatedOutput (n+1) (f i))
      from jointBoxPolarization_eq hbox _ _]
    rw [truncated_identity]
    simp [Matrix.one_apply,f,Fin.ext_iff]
  rw [hm,Matrix.det_one] at hd
  exact one_ne_zero hd

theorem truncated_border_minimum (n ambient : ℕ) (hbox : 2 ≤ 2^ambient) :
    IsLeast {t | encodeTensor ambient (truncatedTensor (n+1)) ∈
      closure (programBoxImage ((n+1)+(n+1)) t ambient (Fin (n+1)))} (n+1) :=
  ⟨truncated_border_upper _ _ (by omega), fun t ht => truncated_border_lower n t ambient hbox ht⟩

/-- Delete n independent output weights while retaining coefficient one
on the last output of an (n+1)-tuple. -/
private theorem select_annihilator (w : Fin t → Fin (n+1) → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) :
    ∃ (S : Finset (Fin t)) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ),
      S.card = n ∧ L (Pi.single (Fin.last n) 1) = 1 ∧ ∀ j ∈ S, L (w j) = 0 := by
  classical
  let π : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun i : Fin n => LinearMap.proj i.castSucc
  have hs : Function.Surjective π := by
    intro z
    refine ⟨Fin.lastCases 0 z,?_⟩
    funext i
    change Fin.lastCases 0 z i.castSucc = z i
    exact Fin.lastCases_castSucc i
  have hspan : Submodule.span ℂ (Set.range (π ∘ w)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,hw,Submodule.map_top,LinearMap.range_eq_top.mpr hs]
  obtain ⟨J,a,ha,hb,hi⟩ := exists_linearIndependent' ℂ (π ∘ w)
  let := Fintype.ofInjective a ha
  let b : Module.Basis J ℂ (Fin n → ℂ) := Module.Basis.mk hi (by rw [hb,hspan])
  let R : (Fin n → ℂ) →ₗ[ℂ] ℂ := b.constr ℂ (fun j => w (a j) (Fin.last n))
  let L := LinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) (Fin.last n) - R.comp π
  refine ⟨Finset.univ.map ⟨a,ha⟩,L,?_,?_,?_⟩
  · rw [Finset.card_map,Finset.card_univ,← Module.finrank_eq_card_basis b]
    simp
  · have hzero : π (Pi.single (Fin.last n) 1) = 0 := by
      funext i
      change (Pi.single (Fin.last n) 1 : Fin (n+1) → ℂ) i.castSucc = 0
      simp [Fin.castSucc_ne_last]
    simp [L,hzero]
  · intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    have he : R (π (w (a k))) = w (a k) (Fin.last n) := by
      have hbk : b k = π (w (a k)) := Module.Basis.mk_apply _ _ _
      rw [← hbk]
      exact b.constr_basis ℂ _ _
    change w (a k) (Fin.last n) - R (π (w (a k))) = 0
    rw [he,sub_self]

private theorem weights_span {n t : ℕ} (w : Fin t → Fin (n+1) → ℂ)
    (G : Fin t → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ i u v, truncatedTensor (n+1) i u v = ∑ j, w j i * G j u v) :
    Submodule.span ℂ (Set.range w) = ⊤ := by
  classical
  let S := Submodule.span ℂ (Set.range w)
  have hs (k : Fin (n+1)) : Pi.single k 1 ∈ S := by
    have he : Pi.single k (1 : ℂ) = ∑ j, G j 0 k • w j := by
      funext i
      by_cases hk : i = k
      · subst i
        simpa [truncatedTensor,Pi.single_apply,mul_comm] using h k 0 k
      · have hv : k.val ≠ i.val := fun he => hk (Fin.ext he.symm)
        simpa [truncatedTensor,Pi.single_apply,hk,hv,mul_comm] using h i 0 k
    rw [he]
    exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  apply top_unique
  intro f _
  have hf : f = ∑ k, f k • Pi.single k (1 : ℂ) := by
    funext i
    simp [Pi.single_apply]
  rw [hf]
  exact S.sum_mem fun k _ => S.smul_mem _ (hs k)

private def contracted (n : ℕ) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun u v => L (fun i => truncatedTensor (n+1) i u v)

private theorem contracted_det (n : ℕ) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ)
    (hL : L (Pi.single (Fin.last n) 1) = 1) : (contracted n L).det ≠ 0 := by
  classical
  let H := (contracted n L).submatrix id Fin.rev
  have hdiag (i : Fin (n+1)) : H i i = 1 := by
    change L (fun a => truncatedTensor (n+1) a i i.rev) = 1
    rw [show (fun a => truncatedTensor (n+1) a i i.rev) = Pi.single (Fin.last n) 1 by
      funext a
      have he : i.val + i.rev.val = n := by rw [Fin.val_rev]; omega
      change (if i.val+i.rev.val = a.val then (1 : ℂ) else 0) = _
      rw [he]
      simp [Pi.single_apply,Fin.ext_iff,eq_comm]]
    exact hL
  have htri : H.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change L (fun a => truncatedTensor (n+1) a i j.rev) = 0
    have hs : n < i.val+j.rev.val := by rw [Fin.val_rev]; omega
    rw [show (fun a => truncatedTensor (n+1) a i j.rev) = 0 by
      funext a
      have hn : i.val+j.rev.val ≠ a.val := by omega
      change (if i.val+j.rev.val = a.val then (1 : ℂ) else 0) = 0
      rw [ite_eq_right hn],map_zero]
  have hdet : H.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  intro hz
  apply hdet
  change ((contracted n L).submatrix id Fin.revPerm).det = 0
  rw [Matrix.det_permute',hz]
  simp

private theorem contracted_rank (n : ℕ) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ)
    (hL : L (Pi.single (Fin.last n) 1) = 1) : (contracted n L).rank = n+1 := by
  rw [Matrix.rank_of_det_ne_zero (contracted_det n L hL),Fintype.card_fin]

private theorem contracted_sum {n t : ℕ} (w : Fin t → Fin (n+1) → ℂ)
    (G : Fin t → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ i u v, truncatedTensor (n+1) i u v = ∑ j, w j i * G j u v)
    (S : Finset (Fin t)) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ)
    (hz : ∀ j ∈ S, L (w j) = 0) (u v : Fin (n+1)) :
    contracted n L u v = ∑ j ∈ Sᶜ, L (w j) * G j u v := by
  classical
  change L (fun i => truncatedTensor (n+1) i u v) = _
  rw [show (fun i => truncatedTensor (n+1) i u v) = ∑ j, G j u v • w j by
    funext i
    simpa [mul_comm] using h i u v]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [← Finset.sum_add_sum_compl S]
  have hs : ∑ j ∈ S, G j u v * L (w j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hz j hj,mul_zero]
  rw [hs,zero_add]
  simp only [mul_comm]

/-- Substitution kills n weights of a truncated (n+1)-output tuple.
The remaining mixed slice has rank n+1. -/
theorem truncated_mixed_lower (p : TupleProgram ((n+1)+(n+1)) t (Fin (n+1)))
    (hp : tensorOfOutput p = truncatedTensor (n+1)) : (n+1) ≤ 2*(t-n) := by
  classical
  obtain ⟨c,a,b,h⟩ := actual_mixedCoefficient_decomposition p
  rw [hp] at h
  let w (j : Fin t) (i : Fin (n+1)) := c i j
  let G (j : Fin t) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun u v =>
    a j (Fin.castAdd (n+1) u)*b j (Fin.natAdd (n+1) v) +
      b j (Fin.castAdd (n+1) u)*a j (Fin.natAdd (n+1) v)
  obtain ⟨S,L,hS,hL,hz⟩ := select_annihilator w (weights_span w G h)
  have hr : (contracted n L).rank ≤ 2*Sᶜ.card := by
    let J := ↥Sᶜ
    have he : contracted n L = (show Matrix (Fin (n+1)) (Fin (n+1)) ℂ from fun u v =>
        ∑ j : J, L (w j.val) * G j.val u v) := by
      ext u v
      rw [contracted_sum w G h S L hz]
      exact (Finset.sum_attach Sᶜ _).symm
    rw [he]
    rw [← Fintype.card_coe Sᶜ]
    exact rank_weighted_pairs
      (fun (j : J) u => a j.val (Fin.castAdd (n+1) u))
      (fun (j : J) u => b j.val (Fin.castAdd (n+1) u))
      (fun (j : J) v => b j.val (Fin.natAdd (n+1) v))
      (fun (j : J) v => a j.val (Fin.natAdd (n+1) v))
      (fun j : J => L (w j.val))
  simpa [contracted_rank n L hL,Finset.card_compl,hS] using hr

private theorem pure_left_coeff_zero (T : Tensor m n k) (a : Fin k) (d : Fin (m+n) →₀ ℕ)
    (hd : ∀ j : Fin n, d (Fin.natAdd m j) = 0) : (tensorPolynomial T a).coeff d = 0 := by
  rw [tensorPolynomial,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial]
  have hne : crossExponent i j ≠ d := by
    intro he
    have h := congrArg (fun e : Fin (m+n) →₀ ℕ => e (Fin.natAdd m j)) he
    have hcross : Fin.castAdd n i ≠ Fin.natAdd m j := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [crossExponent,hcross,hd j] at h
  rw [ite_eq_right hne]

private theorem pure_right_coeff_zero (T : Tensor m n k) (a : Fin k) (d : Fin (m+n) →₀ ℕ)
    (hd : ∀ i : Fin m, d (Fin.castAdd n i) = 0) : (tensorPolynomial T a).coeff d = 0 := by
  rw [tensorPolynomial,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial]
  have hne : crossExponent i j ≠ d := by
    intro he
    have h := congrArg (fun e : Fin (m+n) →₀ ℕ => e (Fin.castAdd n i)) he
    have hcross : Fin.natAdd m j ≠ Fin.castAdd n i := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at this
      omega
    simp [crossExponent,hcross,hd i] at h
  rw [ite_eq_right hne]

private theorem castAdd_ne_natAdd (u : Fin m) (v : Fin n) :
    Fin.castAdd n u ≠ Fin.natAdd m v := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at this
  omega

theorem truncated_polar_blocks (i : Fin n) :
    (quadraticPolarization (truncatedOutput n i)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks 0 (slice (truncatedTensor n) i) (slice (truncatedTensor n) i)ᵀ 0 := by
  ext u v
  rcases u with u | u <;> rcases v with v | v
  · change quadraticPolarization (truncatedOutput n i) (Fin.castAdd n u) (Fin.castAdd n v) = 0
    unfold truncatedOutput
    by_cases h : Fin.castAdd n u = Fin.castAdd n v
    · rw [h,quadraticPolarization_diagonal,pure_left_coeff_zero, mul_zero]
      intro j
      simp only [Finsupp.single_apply,castAdd_ne_natAdd,ite_false]
    · rw [quadraticPolarization_offDiagonal _ h,pure_left_coeff_zero]
      intro j
      simp only [Finsupp.add_apply,Finsupp.single_apply,castAdd_ne_natAdd,ite_false,add_zero]
  · change quadraticPolarization (truncatedOutput n i) (Fin.castAdd n u) (Fin.natAdd n v) =
      truncatedTensor n i u v
    rw [quadraticPolarization_offDiagonal _ (castAdd_ne_natAdd u v)]
    exact tensorPolynomial_mixed _ _ _ _
  · change quadraticPolarization (truncatedOutput n i) (Fin.natAdd n u) (Fin.castAdd n v) =
      truncatedTensor n i v u
    have hs := congrFun (congrFun (polarization_isSymm (homogeneousComponent 2 (truncatedOutput n i)))
      (Fin.castAdd n v)) (Fin.natAdd n u)
    change quadraticPolarization (truncatedOutput n i) (Fin.natAdd n u) (Fin.castAdd n v) =
      quadraticPolarization (truncatedOutput n i) (Fin.castAdd n v) (Fin.natAdd n u) at hs
    rw [hs,quadraticPolarization_offDiagonal _ (castAdd_ne_natAdd v u)]
    exact tensorPolynomial_mixed _ _ _ _
  · change quadraticPolarization (truncatedOutput n i) (Fin.natAdd n u) (Fin.natAdd n v) = 0
    unfold truncatedOutput
    by_cases h : Fin.natAdd n u = Fin.natAdd n v
    · rw [h,quadraticPolarization_diagonal,pure_right_coeff_zero,mul_zero]
      intro j
      simp only [Finsupp.single_apply,Ne.symm (castAdd_ne_natAdd j v),ite_false]
    · rw [quadraticPolarization_offDiagonal _ h,pure_right_coeff_zero]
      intro j
      simp only [Finsupp.add_apply,Finsupp.single_apply,Ne.symm (castAdd_ne_natAdd j u),
        Ne.symm (castAdd_ne_natAdd j v),ite_false,add_zero]

private noncomputable def fullContracted (n : ℕ) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) :
    Matrix (Fin ((n+1)+(n+1))) (Fin ((n+1)+(n+1))) ℂ :=
  fun u v => L (fun i => quadraticPolarization (truncatedOutput (n+1) i) u v)

private theorem fullContracted_rank (n : ℕ) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ)
    (hL : L (Pi.single (Fin.last n) 1) = 1) : (fullContracted n L).rank = 2*(n+1) := by
  classical
  let D := (fullContracted n L).submatrix (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ _)
    (finSumFinEquiv ∘ Equiv.sumComm (Fin (n+1)) (Fin (n+1)))
  let H := contracted n L
  have he : D = Matrix.fromBlocks H 0 0 Hᵀ := by
    ext u v
    have hp (i : Fin (n+1)) := congrFun (congrFun (truncated_polar_blocks (n := n+1) i) u)
      ((Equiv.sumComm _ _) v)
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg L (funext hp)
    · change L (fun i => quadraticPolarization (truncatedOutput (n+1) i)
          (Fin.castAdd (n+1) u) (Fin.castAdd (n+1) v)) = 0
      rw [show (fun i => quadraticPolarization (truncatedOutput (n+1) i)
          (Fin.castAdd (n+1) u) (Fin.castAdd (n+1) v)) = 0 from funext hp,map_zero]
    · change L (fun i => quadraticPolarization (truncatedOutput (n+1) i)
          (Fin.natAdd (n+1) u) (Fin.natAdd (n+1) v)) = 0
      rw [show (fun i => quadraticPolarization (truncatedOutput (n+1) i)
          (Fin.natAdd (n+1) u) (Fin.natAdd (n+1) v)) = 0 from funext hp,map_zero]
    · exact congrArg L (funext hp)
  have hd : H.det ≠ 0 := contracted_det n L hL
  have hdet : D.det ≠ 0 := by
    rw [he,Matrix.det_fromBlocks_zero₂₁,Matrix.det_transpose]
    exact mul_ne_zero hd hd
  have hle := Matrix.rank_submatrix_le (fullContracted n L)
    (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ _) (finSumFinEquiv ∘ Equiv.sumComm (Fin (n+1)) (Fin (n+1)))
  change D.rank ≤ _ at hle
  simp only [Matrix.rank_of_det_ne_zero hdet,Fintype.card_sum,Fintype.card_fin] at hle
  have hupper := Matrix.rank_le_height (fullContracted n L)
  omega

/-- The full polarization requires n+1 products after the n output
weights have been eliminated. This applies to every chronological program. -/
theorem truncated_exact_lower (p : TupleProgram ((n+1)+(n+1)) t (Fin (n+1)))
    (hp : p.output = truncatedOutput (n+1)) : 2*(n+1)-1 ≤ t := by
  classical
  choose c hc using quadratic_output_sum p
  choose a b ha hb hab using quadraticGenerators_factor p.program
  let w (j : Fin t) (i : Fin (n+1)) := c i j
  let A (j : Fin t) (u : Fin ((n+1)+(n+1))) := eval (Pi.single u 1) (a j)
  let B (j : Fin t) (v : Fin ((n+1)+(n+1))) := eval (Pi.single v 1) (b j)
  let F (j : Fin t) : Matrix (Fin ((n+1)+(n+1))) (Fin ((n+1)+(n+1))) ℂ :=
    fun u v => A j u*B j v + B j u*A j v
  have hfull (i : Fin (n+1)) (u v : Fin ((n+1)+(n+1))) :
      quadraticPolarization (truncatedOutput (n+1) i) u v = ∑ j, w j i*F j u v := by
    rw [← hp,quadraticPolarization,hc i,map_sum]
    simp only [map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,w]
    simp_rw [hab,fun j => polarization_mul_linear (ha j) (hb j)]
    rfl
  let G (j : Fin t) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun u v => F j (Fin.castAdd (n+1) u) (Fin.natAdd (n+1) v)
  have hmix (i u v : Fin (n+1)) :
      truncatedTensor (n+1) i u v = ∑ j, w j i*G j u v := by
    have he := hfull i (Fin.castAdd (n+1) u) (Fin.natAdd (n+1) v)
    rw [quadraticPolarization_offDiagonal _ (castAdd_ne_natAdd u v)] at he
    change (tensorPolynomial (truncatedTensor (n+1)) i).coeff (crossExponent u v) = _ at he
    rw [tensorPolynomial_mixed] at he
    exact he
  obtain ⟨S,L,hS,hL,hzero⟩ := select_annihilator w (weights_span w G hmix)
  let J := ↥Sᶜ
  have he : fullContracted n L = (show Matrix (Fin ((n+1)+(n+1))) (Fin ((n+1)+(n+1))) ℂ
      from fun u v => ∑ j : J, L (w j.val)*F j.val u v) := by
    ext u v
    change L (fun i => quadraticPolarization (truncatedOutput (n+1) i) u v) =
      ∑ j : J, L (w j.val)*F j.val u v
    rw [show (fun i => quadraticPolarization (truncatedOutput (n+1) i) u v) =
        ∑ j, F j u v • w j by funext i; simpa [mul_comm] using hfull i u v]
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [← Finset.sum_add_sum_compl S]
    have hz : ∑ j ∈ S, F j u v * L (w j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hzero j hj,mul_zero]
    rw [hz,zero_add]
    simp_rw [mul_comm (F _ _ _) (L _)]
    exact (Finset.sum_attach Sᶜ _).symm
  have hr := rank_weighted_pairs (fun j : J => A j.val) (fun j : J => B j.val)
    (fun j : J => B j.val) (fun j : J => A j.val) (fun j : J => L (w j.val))
  change (show Matrix (Fin ((n+1)+(n+1))) (Fin ((n+1)+(n+1))) ℂ from
    fun u v => ∑ j : J, L (w j.val)*F j.val u v).rank ≤ _ at hr
  rw [← he,fullContracted_rank n L hL,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,hS] at hr
  omega

theorem truncated_exact_minimum (n : ℕ) :
    IsLeast {t | truncatedOutput (n+1) ∈ ExactOutput ((n+1)+(n+1)) t (Fin (n+1))}
      (2*(n+1)-1) :=
  ⟨truncated_exact_upper _ (by omega),fun _ ⟨p,hp⟩ => truncated_exact_lower p hp⟩

private theorem finite_pair_compiler
    (T : Tensor n n n) (c : Fin n → Fin t → ℂ)
    (L : Fin t → Matrix (Fin n) (Fin 2) ℂ)
    (R : Fin t → Matrix (Fin 2) (Fin n) ℂ)
    (h : ∀ i u v, T i u v = ∑ j, c i j * (L j * R j) u v) :
    ∃ p : TupleProgram (n+n) t (Fin n), tensorOfOutput p = T := by
  apply (actual_mixed_iff_rank_two (t := t) T).2
  exact ⟨c,fun j => L j * R j,fun j => (Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_le_width (L j)),h⟩

theorem truncated_three_mixed_upper :
    ∃ p : TupleProgram 6 4 (Fin 3), tensorOfOutput p = truncatedTensor 3 := by
  let c : Fin 3 → Fin 4 → ℂ := ![![1,0,0,0],![0,1,0,0],![0,0,1,1]]
  let L : Fin 4 → Matrix (Fin 3) (Fin 2) ℂ :=
    ![!![1,0;0,0;0,0], !![1,0;0,1;0,0], !![1,0;0,1;0,0], !![0,0;0,0;1,0]]
  let R : Fin 4 → Matrix (Fin 2) (Fin 3) ℂ :=
    ![!![1,0,0;0,0,0], !![0,1,0;1,0,0], !![0,0,1;0,1,0], !![1,0,0;0,0,0]]
  apply finite_pair_compiler (truncatedTensor 3) c L R
  intro i u v
  have h (j : Fin 4) : (L j*R j) u v =
      L j u 0*R j 0 v+L j u 1*R j 1 v := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp_rw [h]
  fin_cases i <;> fin_cases u <;> fin_cases v <;>
    norm_num [truncatedTensor,c,L,R,Fin.sum_univ_succ]

theorem truncated_four_mixed_upper :
    ∃ p : TupleProgram 8 5 (Fin 4), tensorOfOutput p = truncatedTensor 4 := by
  let c : Fin 4 → Fin 5 → ℂ := ![![1,0,0,0,0],![0,1,0,0,0],![1,0,-1,0,1],![0,0,1,1,0]]
  let L : Fin 5 → Matrix (Fin 4) (Fin 2) ℂ :=
    ![!![1,0;0,0;0,0;0,0], !![1,0;0,1;0,0;0,0], !![0,0;1,0;0,1;0,0],
      !![1,0;0,0;0,0;0,1], !![1,0;0,1;-1,1;0,0]]
  let R : Fin 5 → Matrix (Fin 2) (Fin 4) ℂ :=
    ![!![1,0,0,0;0,0,0,0], !![0,1,0,0;1,0,0,0], !![0,0,1,0;0,1,0,0],
      !![0,0,0,1;1,0,0,0], !![-1,0,1,0;0,1,1,0]]
  apply finite_pair_compiler (truncatedTensor 4) c L R
  intro i u v
  have h (j : Fin 5) : (L j*R j) u v =
      L j u 0*R j 0 v+L j u 1*R j 1 v := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp_rw [h]
  fin_cases i <;> fin_cases u <;> fin_cases v <;>
    norm_num [truncatedTensor,c,L,R,Fin.sum_univ_succ]

theorem truncated_three_mixed_minimum :
    IsLeast {t | ∃ p : TupleProgram 6 t (Fin 3), tensorOfOutput p = truncatedTensor 3} 4 := by
  refine ⟨truncated_three_mixed_upper,?_⟩
  rintro t ⟨p,hp⟩
  have := truncated_mixed_lower (n := 2) p hp
  omega

theorem truncated_four_mixed_minimum :
    IsLeast {t | ∃ p : TupleProgram 8 t (Fin 4), tensorOfOutput p = truncatedTensor 4} 5 := by
  refine ⟨truncated_four_mixed_upper,?_⟩
  rintro t ⟨p,hp⟩
  have := truncated_mixed_lower (n := 3) p hp
  omega

set_option maxHeartbeats 650000 in
/-- At length five, the explicit paired construction gives an eight-product
upper bound. The general substitution theorem gives a lower bound of seven. -/
theorem truncated_five_mixed_upper :
    ∃ p : TupleProgram 10 8 (Fin 5), tensorOfOutput p = truncatedTensor 5 := by
  let c : Fin 5 → Fin 8 → ℂ :=
    ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![1,0,-1,0,1,0,0,0],
      ![0,0,1,1,0,0,0,0],![0,0,0,0,0,1,1,1]]
  let L : Fin 8 → Matrix (Fin 5) (Fin 2) ℂ :=
    ![!![1,0;0,0;0,0;0,0;0,0], !![1,0;0,1;0,0;0,0;0,0],
      !![0,0;1,0;0,1;0,0;0,0], !![1,0;0,0;0,0;0,1;0,0],
      !![1,0;0,1;-1,1;0,0;0,0], !![1,0;0,0;0,0;0,0;0,1],
      !![0,0;1,0;0,0;0,1;0,0], !![0,0;0,0;1,0;0,0;0,0]]
  let R : Fin 8 → Matrix (Fin 2) (Fin 5) ℂ :=
    ![!![1,0,0,0,0;0,0,0,0,0], !![0,1,0,0,0;1,0,0,0,0],
      !![0,0,1,0,0;0,1,0,0,0], !![0,0,0,1,0;1,0,0,0,0],
      !![-1,0,1,0,0;0,1,1,0,0], !![0,0,0,0,1;1,0,0,0,0],
      !![0,0,0,1,0;0,1,0,0,0], !![0,0,1,0,0;0,0,0,0,0]]
  apply finite_pair_compiler (truncatedTensor 5) c L R
  intro i u v
  have h (j : Fin 8) : (L j*R j) u v =
      L j u 0*R j 0 v+L j u 1*R j 1 v := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp_rw [h]
  fin_cases i <;> norm_num [c,Fin.sum_univ_succ] <;>
    fin_cases u <;> fin_cases v <;> norm_num [truncatedTensor,L,R]

theorem truncated_five_mixed_lower (p : TupleProgram 10 t (Fin 5))
    (hp : tensorOfOutput p = truncatedTensor 5) : 7 ≤ t := by
  have := truncated_mixed_lower (n := 4) p hp
  omega

private theorem leftOperand_le (u : Fin m → ℂ) (s : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hu : ∀ j, ‖u j‖ ≤ R) (k : Fin (1+(m+n+s))) :
    ‖leftOperand (n := n) u s k‖ ≤ R := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases
    (Fin.addCases (fun _ => ?_) (fun _ => ?_)) (fun _ => ?_)) k
  all_goals simp only [leftOperand,Fin.addCases_left,Fin.addCases_right,norm_zero]
  all_goals first | exact hR | exact hu _

private theorem rightOperand_le (v : Fin n → ℂ) (s : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) (k : Fin (1+(m+n+s))) :
    ‖rightOperand (m := m) v s k‖ ≤ R := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases
    (Fin.addCases (fun _ => ?_) (fun _ => ?_)) (fun _ => ?_)) k
  all_goals simp only [rightOperand,Fin.addCases_left,Fin.addCases_right,norm_zero]
  all_goals first | exact hR | exact hv _

/-- The chronological operands of a separated program are input forms.
Bounded evaluation vectors therefore bound every actual operand slot. -/
private theorem separated_operand_bound (u : Fin t → Fin m → ℂ) (v : Fin t → Fin n → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hu : ∀ j i, ‖u j i‖ ≤ R) (hv : ∀ j i, ‖v j i‖ ≤ R)
    (j : Fin t) (k : Fin (1+(m+n+j.val))) :
    ‖(operands (separatedProgram u v) j).1 k‖ ≤ R ∧
      ‖(operands (separatedProgram u v) j).2 k‖ ≤ R := by
  induction t with
  | zero => exact j.elim0
  | succ t ih =>
    revert k
    refine Fin.lastCases ?_ (fun j k => ?_) j
    · intro k
      simp only [separatedProgram,operands,Fin.lastCases_last]
      exact ⟨leftOperand_le _ _ _ hR (hu 0) k,rightOperand_le _ _ _ hR (hv 0) k⟩
    · simp only [separatedProgram,operands,Fin.lastCases_castSucc]
      exact ih (u ∘ Fin.succ) (v ∘ Fin.succ) (fun j => hu j.succ) (fun j => hv j.succ) j k

/-- Bounding both input rows and the readout controls every compiler slot. -/
theorem Decomposition.slotHeight_le (D : Decomposition m n k t) (M : ℕ)
    (hu : ∀ j i, ‖D.left j i‖ ≤ (M : ℝ))
    (hv : ∀ j i, ‖D.right j i‖ ≤ (M : ℝ))
    (hw : ∀ i j, ‖D.weight i j‖ ≤ (M : ℝ)) : slotHeight D.program ≤ M := by
  apply (slotHeight_le_iff D.program M).2
  rintro (⟨j,b,k⟩ | ⟨i,k⟩)
  · cases b
    · exact (separated_operand_bound D.left D.right M (Nat.cast_nonneg _) hu hv j k).1
    · exact (separated_operand_bound D.left D.right M (Nat.cast_nonneg _) hu hv j k).2
  · change ‖linearReadout (D.weight i) k‖ ≤ _
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun j => ?_)) k
    · simp [linearReadout]
    · simp [linearReadout]
    · simpa [linearReadout] using hw i j

/-- The cyclic phase has unit modulus. -/
theorem root_norm (N : ℕ) : ‖root N‖ = 1 := by
  unfold root
  rw [show 2 * (Real.pi : ℂ) * Complex.I / N =
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Scale both operands and compensate in the output rows. -/
noncomputable def scaledDecomposition (D : Decomposition m n k t) (σ : ℂ) :
    Decomposition m n k t :=
  ⟨fun j i => σ*D.left j i,fun j i => σ*D.right j i,fun i j => D.weight i j/σ^2⟩

private theorem scaledDecomposition_tensor (D : Decomposition m n k t) (σ : ℂ)
    (hσ : σ ≠ 0) : (scaledDecomposition D σ).tensor = D.tensor := by
  funext i j k
  unfold Decomposition.tensor
  apply Finset.sum_congr rfl
  intro a _
  dsimp [scaledDecomposition]
  field_simp

private theorem encode_dist_bound (T U : Tensor m n k) (ambient : ℕ) (ε : ℝ)
    (he : 0 ≤ ε) (h : ∀ i j k, dist (T i j k) (U i j k) ≤ ε) :
    dist (encodeTensor ambient T) (encodeTensor ambient U) ≤ ε := by
  apply (dist_pi_le_iff he).2
  rintro ⟨i,e⟩
  change dist ((tensorPolynomial T i).coeff (boxExponent e))
    ((tensorPolynomial U i).coeff (boxExponent e)) ≤ ε
  by_cases hx : ∃ j k, crossExponent j k = boxExponent e
  · obtain ⟨j,k,hjk⟩ := hx
    rw [← hjk,tensorPolynomial_mixed,tensorPolynomial_mixed]
    exact h i j k
  · have hz (V : Tensor m n k) : (tensorPolynomial V i).coeff (boxExponent e) = 0 := by
      rw [tensorPolynomial,coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [coeff_monomial,ite_eq_right (fun hh => hx ⟨j,k,hh⟩)]
    rw [hz,hz,dist_self]
    exact he

/-- The balanced parallel construction works at any integer height M
with n times M cubed times ρ to the power n−1 at least one. Its full coefficient
error is at most ρ to the power n. -/
theorem truncated_fourier_parallel (n ambient M : ℕ) (hn : 0 < n) (hM : 1 ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hb : 1 ≤ n * (M : ℝ)^3 * ρ^(n-1)) :
    ∃ p : TupleProgram (n+n) n (Fin n), IsSeparated p ∧ slotHeight p ≤ M ∧
      dist (encodeTensor ambient (truncatedTensor n))
        (fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e) ≤ ρ^n := by
  let D := evaluationDecomposition n n (ρ : ℂ)
  let S := scaledDecomposition D (M : ℂ)
  have hmR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hmC : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : S.tensor = wrappedTensor n n (ρ : ℂ) :=
    (scaledDecomposition_tensor D _ hmC).trans (evaluationDecomposition_tensor _ _ hn.ne' le_rfl _ hρC)
  have ha (j : Fin n) : ρ^j.val ≤ 1 := pow_le_one₀ hρ.le hρ₁
  have hweight (i j : Fin n) : ‖S.weight i j‖ ≤ (M : ℝ) := by
    change ‖(root n ^ (j.val*(n-i.val)) / ((n : ℂ)*(ρ : ℂ)^i.val)) / (M : ℂ)^2‖ ≤ _
    rw [norm_div,norm_div,norm_pow,root_norm,one_pow,norm_mul,norm_natCast,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hρ.le,norm_pow,norm_natCast]
    rw [div_div,div_le_iff₀ (by positivity)]
    have hp : ρ^(n-1) ≤ ρ^i.val := pow_le_pow_of_le_one hρ.le hρ₁ (by omega)
    calc
      1 ≤ n * (M : ℝ)^3 * ρ^(n-1) := hb
      _ ≤ n * (M : ℝ)^3 * ρ^i.val := by gcongr
      _ = _ := by ring
  have hop (i j : Fin n) :
      ‖(M : ℂ)*((ρ : ℂ)^i.val*root n^(j.val*i.val))‖ ≤ (M : ℝ) := by
    simp only [norm_mul,norm_natCast,norm_pow,Complex.norm_real,Real.norm_of_nonneg hρ.le,
      root_norm,one_pow,mul_one]
    exact mul_le_of_le_one_right (by positivity) (ha i)
  refine ⟨S.program,⟨S,rfl⟩,Decomposition.slotHeight_le S M (fun j i => hop i j)
    (fun j i => hop i j) hweight,?_⟩
  have he : (fun (i,e) => coefficientsInBox (ambient := ambient) (S.program.output i) e) =
      encodeTensor ambient (wrappedTensor n n (ρ : ℂ)) := by
    funext ⟨i,e⟩
    change (S.program.output i).coeff _ = _
    rw [Decomposition.output_polynomial,ht]
    rfl
  rw [he]
  apply encode_dist_bound _ _ _ _ (by positivity)
  intro i j k
  by_cases h : j.val+k.val = i.val
  · simp [truncatedTensor,wrappedTensor,h,hρ.le]
  · by_cases h' : j.val+k.val = i.val+n
    · simp [truncatedTensor,wrappedTensor,h',hn.ne',dist_eq_norm,Real.norm_of_nonneg hρ.le]
    · simp [truncatedTensor,wrappedTensor,h,h',hρ.le]

/-- The balanced parallel construction works at any integer height M
with M cubed times ρ to the power n−1 at least one. Its full coefficient
error is at most ρ to the power n. -/
theorem truncated_balanced_parallel (n ambient M : ℕ) (hn : 0 < n) (hM : 1 ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hb : 1 ≤ (M : ℝ)^3 * ρ^(n-1)) :
    ∃ p : TupleProgram (n+n) n (Fin n), IsSeparated p ∧ slotHeight p ≤ M ∧
      dist (encodeTensor ambient (truncatedTensor n))
        (fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e) ≤ ρ^n := by
  apply truncated_fourier_parallel n ambient M hn hM ρ hρ hρ₁
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hb

/-- The dual-number case has the same W tensor with the readouts reversed. -/
theorem truncated_two_is_W (i j k : Fin 2) :
    truncatedTensor 2 i j k = W i.rev j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [truncatedTensor,W,Fin.val_rev]

theorem truncated_box_exact_lower (n t ambient : ℕ) (hbox : 2 ≤ 2^ambient)
    (hs : 2^t ≤ 2^ambient)
    (h : encodeTensor ambient (truncatedTensor (n+1)) ∈
      programBoxImage ((n+1)+(n+1)) t ambient (Fin (n+1))) :
    2*(n+1)-1 ≤ t := by
  obtain ⟨p,hp⟩ := h
  apply truncated_exact_lower p
  funext i
  have he : coefficientsInBox (ambient := ambient) (p.output i) =
      coefficientsInBox (ambient := ambient) (truncatedOutput (n+1) i) :=
    funext fun e => congrFun hp (i,e)
  have ht : (truncatedOutput (n+1) i).totalDegree ≤ 2^ambient :=
    (truncatedOutput_homogeneous _ _).totalDegree_le.trans hbox
  simpa only [polynomialFromBox_coefficientsInBox ((output_degree_bound p i).trans hs),
    polynomialFromBox_coefficientsInBox ht] using congrArg polynomialFromBox he

private theorem truncated_mixed_border_upper (n : ℕ) (hn : 0 < n) :
    truncatedTensor n ∈ closure (Set.range (@tensorOfOutput n n n n)) := by
  have hbox : 2 ≤ 2^(1 : ℕ) := by decide
  have h := truncated_border_upper n 1 hn
  let decode (c : Fin n × DegreeBox (n+n) 1 → ℂ) : Tensor n n n := decodeTensor hbox c
  have hcont : Continuous decode := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    exact continuous_apply _
  have htarget : decode (encodeTensor 1 (truncatedTensor n)) = truncatedTensor n :=
    decodeTensor_encodeTensor hbox _
  rw [← htarget]
  apply closure_mono _ (hcont.continuousWithinAt.mem_closure_image h)
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  refine ⟨p,?_⟩
  funext i j k
  simp [decode,decodeTensor,tensorOfOutput,coefficientsInBox]

private theorem truncated_mixed_border_lower (n t : ℕ)
    (h : truncatedTensor (n+1) ∈ closure (Set.range (@tensorOfOutput (n+1) (n+1) t (n+1)))) :
    n+1 ≤ t := by
  let block (T : Tensor (n+1) (n+1) (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun i j => T i 0 j
  have hc : Continuous block := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp ((continuous_apply 0).comp (continuous_apply i))
  have closed : IsClosed {T | (block T).rank ≤ t} := by
    have he : {T | (block T).rank ≤ t} =
        ⋂ a : Fin (t+1) → Fin (n+1), ⋂ b : Fin (t+1) → Fin (n+1),
          {T | ((block T).submatrix a b).det = 0} := by
      ext T
      simp [rank_le_iff_minors_zero]
    rw [he]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((hc.matrix_submatrix a b).matrix_det) continuous_const
  have hs : Set.range (@tensorOfOutput (n+1) (n+1) t (n+1)) ⊆ {T | (block T).rank ≤ t} := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨c,a,b,he⟩ := actual_mixedCoefficient_decomposition p
    let A : Matrix (Fin (n+1)) (Fin t) ℂ := c
    let B : Matrix (Fin t) (Fin (n+1)) ℂ := fun s j =>
      a s (Fin.castAdd (n+1) 0)*b s (Fin.natAdd (n+1) j) +
        b s (Fin.castAdd (n+1) 0)*a s (Fin.natAdd (n+1) j)
    have hAB : block (tensorOfOutput p) = A*B := by
      ext i j
      rw [Matrix.mul_apply]
      exact he i 0 j
    change (block (tensorOfOutput p)).rank ≤ t
    rw [hAB]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width A)
  have hb := closure_minimal hs closed h
  have hi : block (truncatedTensor (n+1)) = 1 := by
    ext i j
    simp [block,truncatedTensor,Matrix.one_apply,Fin.ext_iff,eq_comm]
  change (block (truncatedTensor (n+1))).rank ≤ t at hb
  simpa [hi] using hb

theorem truncated_mixed_border_minimum (n : ℕ) :
    IsLeast {t | truncatedTensor (n+1) ∈
      closure (Set.range (@tensorOfOutput (n+1) (n+1) t (n+1)))} (n+1) :=
  ⟨truncated_mixed_border_upper _ (by omega),fun t ht => truncated_mixed_border_lower n t ht⟩
end Incidence.BilinearTensor
