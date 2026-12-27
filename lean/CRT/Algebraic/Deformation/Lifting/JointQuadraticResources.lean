module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Lifting.BilinearTensor
public import CRT.Complexity.QuantitativeEscape

/-!
# Shared quadratic and mixed resources

For mixed outputs start with `actual_mixed_iff_rank_two_basis` when the
slice dimension equals the budget. Other coefficients are unrestricted.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Topology

noncomputable section

/-- Flatten a tuple of quadratic observations along the output index.
Higher-degree intermediate and output terms do not enter this observation. -/
def jointQuadratic (f : ι → Polynomials r) : Matrix ι (Fin r × Fin r) ℂ :=
  fun i uv => quadraticPolarization (f i) uv.1 uv.2

theorem jointQuadratic_rank_le [Fintype ι] (p : TupleProgram r t ι) :
    (jointQuadratic p.output).rank ≤ t := by
  classical
  choose c hc using quadratic_output_sum p
  let A : Matrix ι (Fin t) ℂ := c
  let B : Matrix (Fin t) (Fin r × Fin r) ℂ :=
    fun j uv => polarization (quadraticGenerators p.program j) uv.1 uv.2
  have hm : jointQuadratic p.output = A * B := by
    ext i uv
    rw [Matrix.mul_apply]
    simp [jointQuadratic, quadraticPolarization, hc i, A, B, smul_eq_mul]
  rw [hm]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- The mixed block has a common two-term-per-gate decomposition across
all outputs, including for unrestricted programs with higher-degree registers. -/
theorem mixedQuadratic_decomposition (p : TupleProgram r t ι)
    (left : L → Fin r) (right : R → Fin r) :
    ∃ (c : ι → Fin t → ℂ) (a b : Fin t → Fin r → ℂ),
      ∀ i u v, quadraticPolarization (p.output i) (left u) (right v) =
        ∑ j, c i j * (a j (left u) * b j (right v) + b j (left u) * a j (right v)) := by
  choose c hc using quadratic_output_sum p
  choose a b ha hb hab using quadraticGenerators_factor p.program
  refine ⟨c, fun j k => eval (Pi.single k 1) (a j), fun j k => eval (Pi.single k 1) (b j), ?_⟩
  intro i u v
  unfold quadraticPolarization
  rw [hc i, map_sum]
  simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hab, fun j => polarization_mul_linear (ha j) (hb j)]


/-- Off-diagonal entries recover the genuine mixed coefficients, even
when the full polynomial has higher terms. -/
theorem quadraticPolarization_offDiagonal (f : Polynomials r) {i j : Fin r} (hij : i ≠ j) :
    quadraticPolarization f i j = f.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  let d := Finsupp.single i 1 + Finsupp.single j 1
  let q := homogeneousComponent 2 f
  have hdeg : d.degree = 2 := by simp [d, map_add, Finsupp.degree_single]
  have hc : q.coeff d = f.coeff d := by
    simp [q, coeff_homogeneousComponent, hdeg]
  rw [← hc]
  have hq : matrixQuadratic (polarization q) = q :=
    matrixQuadratic_polarization (homogeneousComponent_isHomogeneous 2 f)
  rw [← congrArg (fun p : Polynomials r => p.coeff d) hq]
  change polarization q i j = (matrixQuadratic (polarization q)).coeff d
  have hentry (u v : Fin r) (a : ℂ) :
      (a • ((X u : Polynomials r) * X v)).coeff d =
        (if u = i ∧ v = j then a else 0) + (if u = j ∧ v = i then a else 0) := by
    rw [X, X, monomial_mul_monomial, coeff_smul, coeff_monomial]
    have he (h : Finsupp.single u 1 + Finsupp.single v 1 = d) :
        (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
      have hi := congrArg (fun x : Fin r →₀ ℕ => x i) h
      have hj := congrArg (fun x : Fin r →₀ ℕ => x j) h
      by_cases hui : u = i <;> by_cases huj : u = j <;>
        by_cases hvi : v = i <;> by_cases hvj : v = j <;>
        simp [d, hui, huj, hvi, hvj, hij, hij.symm] at hi hj ⊢
    by_cases h₁ : u = i ∧ v = j
    · obtain ⟨rfl,rfl⟩ := h₁
      simp [d, hij]
    by_cases h₂ : u = j ∧ v = i
    · obtain ⟨rfl,rfl⟩ := h₂
      simp [d, hij, hij.symm, add_comm]
    have hn : Finsupp.single u 1 + Finsupp.single v 1 ≠ d :=
      fun h => (he h).elim h₁ h₂
    simp [h₁, h₂, hn]
  change polarization q i j = (∑ u, ∑ v, (polarization q u v / 2) •
    ((X u : Polynomials r) * X v)).coeff d
  have hsum (a b : Fin r) : (∑ u, ∑ v, if u = a ∧ v = b then
      polarization q u v / 2 else 0) = polarization q a b / 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro u _ hu
      simp [hu]
    · simp
  simp only [coeff_sum, hentry, Finset.sum_add_distrib, hsum]
  have hs : polarization q j i = polarization q i j := congrFun (congrFun (polarization_isSymm q) i) j
  rw [hs]
  ring

theorem quadraticPolarization_diagonal (f : Polynomials r) (i : Fin r) :
    quadraticPolarization f i i = 2 * f.coeff (Finsupp.single i 2) := by
  classical
  let d := Finsupp.single i 2
  let q := homogeneousComponent 2 f
  have hc : q.coeff d = f.coeff d := by
    simp [q,d,coeff_homogeneousComponent,Finsupp.degree_single]
  rw [← hc]
  have hq : matrixQuadratic (polarization q) = q :=
    matrixQuadratic_polarization (homogeneousComponent_isHomogeneous 2 f)
  rw [← congrArg (fun p : Polynomials r => p.coeff d) hq]
  change polarization q i i = 2 * (∑ u, ∑ v, (polarization q u v / 2) •
    ((X u : Polynomials r) * X v)).coeff d
  have hentry (u v : Fin r) (a : ℂ) :
      (a • ((X u : Polynomials r) * X v)).coeff d =
        if u = i ∧ v = i then a else 0 := by
    rw [X,X,monomial_mul_monomial,coeff_smul,coeff_monomial]
    by_cases h : u = i ∧ v = i
    · obtain ⟨rfl,rfl⟩ := h
      have hh : Finsupp.single v (1 : ℕ) + Finsupp.single v 1 = d := by
        rw [← Finsupp.single_add]
      simp [hh]
    · have hn : Finsupp.single u (1 : ℕ) + Finsupp.single v 1 ≠ d := by
        intro he
        have hv := congrArg (fun s : Fin r →₀ ℕ => s i) he
        by_cases hu : u = i <;> by_cases hv' : v = i <;>
          simp [d,hu,hv'] at hv h
      simp [h,hn]
  simp only [coeff_sum,hentry]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro u _ hu
    simp [hu]
  · simp

/-- The existing separated semantic extraction also makes sense on any
unrestricted tuple. Each actual product supplies two cross factors with
the same output weight. -/
theorem actual_mixedCoefficient_decomposition (p : TupleProgram (m+n) t (Fin k)) :
    ∃ (c : Fin k → Fin t → ℂ) (a b : Fin t → Fin (m+n) → ℂ),
      ∀ i u v, BilinearTensor.tensorOfOutput p i u v =
        ∑ j, c i j * (a j (Fin.castAdd n u) * b j (Fin.natAdd m v) +
          b j (Fin.castAdd n u) * a j (Fin.natAdd m v)) := by
  obtain ⟨c,a,b,h⟩ := mixedQuadratic_decomposition p (Fin.castAdd n) (Fin.natAdd m)
  refine ⟨c,a,b,fun i u v => ?_⟩
  have huv : Fin.castAdd n u ≠ Fin.natAdd m v := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [← h, quadraticPolarization_offDiagonal _ huv]
  rfl

private noncomputable def linearPolynomial (a : Fin r → ℂ) : Polynomials r :=
  ∑ j, C (a j) * X j

private theorem linearPolynomial_homogeneous (a : Fin r → ℂ) :
    (linearPolynomial a).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact (isHomogeneous_X ℂ j).C_mul (a j)

private theorem linearPolynomial_eval (a : Fin r → ℂ) (k : Fin r) :
    eval (Pi.single k 1) (linearPolynomial a) = a k := by
  classical
  simp [linearPolynomial, Pi.single_apply, eq_comm]

/-- The paired factors with common output weights characterize the
actual mixed image at the original (unrestricted) product budget. -/
theorem actual_mixed_iff_paired (T : BilinearTensor.Tensor m n k) :
    (∃ p : TupleProgram (m+n) t (Fin k), BilinearTensor.tensorOfOutput p = T) ↔
    ∃ (c : Fin k → Fin t → ℂ) (a b : Fin t → Fin (m+n) → ℂ),
      ∀ i u v, T i u v =
        ∑ j, c i j * (a j (Fin.castAdd n u) * b j (Fin.natAdd m v) +
          b j (Fin.castAdd n u) * a j (Fin.natAdd m v)) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact actual_mixedCoefficient_decomposition p
  · rintro ⟨c,a,b,h⟩
    let f (i : Fin k) := ∑ j, c i j • (linearPolynomial (a j) * linearPolynomial (b j))
    have hf (i : Fin k) : (f i).IsHomogeneous 2 := by
      apply IsHomogeneous.sum
      intro j _
      rw [smul_eq_C_mul]
      exact ((linearPolynomial_homogeneous _).mul (linearPolynomial_homogeneous _)).C_mul _
    obtain ⟨p,hp⟩ := (quadratic_tuple_iff_shared_factors f (fun i => (hf i).totalDegree_le)).2
      ⟨linearPolynomial ∘ a,linearPolynomial ∘ b,fun j => linearPolynomial_homogeneous (a j),fun j => linearPolynomial_homogeneous (b j),
        fun i => ⟨c i,homogeneousComponent_eq_self (hf i)⟩⟩
    refine ⟨p,funext fun i => funext fun u => funext fun v => ?_⟩
    have huv : Fin.castAdd n u ≠ Fin.natAdd m v := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    change (p.output i).coeff _ = _
    rw [BilinearTensor.crossExponent, ← quadraticPolarization_offDiagonal _ huv, hp, h]
    unfold quadraticPolarization
    rw [homogeneousComponent_eq_self (hf i)]
    simp only [f, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [fun j => polarization_mul_linear (linearPolynomial_homogeneous (a j))
      (linearPolynomial_homogeneous (b j)), linearPolynomial_eval]

private theorem rank_two_outer (M : Matrix (Fin m) (Fin n) ℂ) (hM : M.rank ≤ 2) :
    ∃ (u : Fin 2 → Fin m → ℂ) (v : Fin 2 → Fin n → ℂ),
      ∀ i j, M i j = u 0 i * v 0 j + u 1 i * v 1 j := by
  classical
  let S := Submodule.span ℂ (Set.range M.col)
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range M.col)
  have hr : Module.finrank ℂ S = M.rank := M.rank_eq_finrank_span_cols.symm
  let b : Module.Basis (Fin M.rank) ℂ S := hr ▸ Module.finBasis ℂ S
  let col (j : Fin n) : S := ⟨M.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  have he (i : Fin m) (j : Fin n) :
      M i j = ∑ a, (b a).val i * b.repr (col j) a := by
    have h := congrArg (fun w : S => w.val i) (b.sum_repr (col j))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    change (col j).val i = _
    simpa only [mul_comm] using h.symm
  let d := 2-M.rank
  have hcount : M.rank + d = 2 := Nat.add_sub_of_le hM
  have hpad : ∃ (u : Fin (M.rank+d) → Fin m → ℂ) (v : Fin (M.rank+d) → Fin n → ℂ),
      ∀ i j, M i j = ∑ a, u a i * v a j := by
    refine ⟨Fin.addCases (fun a => (b a).val) (fun _ => 0),
      Fin.addCases (fun a j => b.repr (col j) a) (fun _ => 0),?_⟩
    intro i j
    simpa [Fin.sum_univ_add] using he i j
  obtain ⟨u,v,h⟩ := (congrArg (fun z => ∃ (u : Fin z → Fin m → ℂ)
    (v : Fin z → Fin n → ℂ), ∀ i j, M i j = ∑ a, u a i * v a j) hcount).mp hpad
  exact ⟨u,v,fun i j => by simpa [Fin.sum_univ_two] using h i j⟩

/-- Each actual product supplies a matrix of rank at most two, with
one common output weight for both cross terms. Conversely every such
family can be compiled to an actual unrestricted tuple program. -/
theorem actual_mixed_iff_rank_two (T : BilinearTensor.Tensor m n k) :
    (∃ p : TupleProgram (m+n) t (Fin k), BilinearTensor.tensorOfOutput p = T) ↔
      ∃ (c : Fin k → Fin t → ℂ) (M : Fin t → Matrix (Fin m) (Fin n) ℂ),
        (∀ a, (M a).rank ≤ 2) ∧ ∀ i u v, T i u v = ∑ a, c i a * M a u v := by
  rw [actual_mixed_iff_paired]
  constructor
  · rintro ⟨c,a,b,h⟩
    let L (j : Fin t) : Matrix (Fin m) (Fin 2) ℂ :=
      fun u i => ![a j (Fin.castAdd n u), b j (Fin.castAdd n u)] i
    let R (j : Fin t) : Matrix (Fin 2) (Fin n) ℂ :=
      fun i v => ![b j (Fin.natAdd m v), a j (Fin.natAdd m v)] i
    refine ⟨c,fun j => L j * R j,fun j => ?_,fun i u v => ?_⟩
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    · rw [h]
      apply Finset.sum_congr rfl
      intro j _
      change _ = c i j * (L j * R j) u v
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      rfl
  · rintro ⟨c,M,hM,h⟩
    choose u v hv using fun j => rank_two_outer (M j) (hM j)
    refine ⟨c,fun j => Fin.addCases (u j 0) (v j 1),
      fun j => Fin.addCases (u j 1) (v j 0),fun i x y => ?_⟩
    simpa only [hv,Fin.addCases_left,Fin.addCases_right] using h i x y

/-- At budget equal to the slice-space dimension, the rank-two matrices
must form a basis of the slice space itself. -/
theorem actual_mixed_iff_rank_two_basis (T : BilinearTensor.Tensor m n k)
    (ht : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun i => (Matrix.of (T i) : Matrix (Fin m) (Fin n) ℂ)))) = t) :
    (∃ p : TupleProgram (m+n) t (Fin k), BilinearTensor.tensorOfOutput p = T) ↔
      ∃ M : Fin t → Matrix (Fin m) (Fin n) ℂ, LinearIndependent ℂ M ∧
        (∀ a, (M a).rank ≤ 2) ∧
        Submodule.span ℂ (Set.range M) = Submodule.span ℂ (Set.range (fun i => Matrix.of (T i))) := by
  classical
  rw [actual_mixed_iff_rank_two]
  constructor
  · rintro ⟨c,M,hM,h⟩
    have hle : Submodule.span ℂ (Set.range (fun i => Matrix.of (T i))) ≤ Submodule.span ℂ (Set.range M) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (Submodule.mem_span_range_iff_exists_fun ℂ).2
      refine ⟨c i,?_⟩
      ext u v
      change (∑ j, c i j • M j) u v = T i u v
      simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using (h i u v).symm
    let := FiniteDimensional.span_of_finite ℂ (Set.finite_range M)
    have he := Submodule.eq_of_le_of_finrank_le hle
      ((finrank_range_le_card M).trans_eq (by simpa using ht.symm))
    refine ⟨M,linearIndependent_iff_card_eq_finrank_span.mpr ?_,hM,he.symm⟩
    change Fintype.card (Fin t) = Module.finrank ℂ (Submodule.span ℂ (Set.range M))
    rw [← he, ht, Fintype.card_fin]
  · rintro ⟨M,_,hM,he⟩
    have mem (i : Fin k) : Matrix.of (T i) ∈ Submodule.span ℂ (Set.range M) := by
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self i)
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem i)
    refine ⟨c,M,hM,fun i u v => ?_⟩
    have hh := congrFun (congrFun (hc i) u) v
    change (∑ j, c i j • M j) u v = T i u v at hh
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh.symm

/-- The diagonal pencil with coordinate forms a, b, a+b, a-b. -/
def diagonalPencil (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![a,b,a+b,a-b]

theorem diagonalPencil_rank_ge_three (a b : ℂ) (hne : a ≠ 0 ∨ b ≠ 0) :
    3 ≤ (diagonalPencil a b).rank := by
  classical
  let w : Fin 4 → ℂ := ![a,b,a+b,a-b]
  have lower (f : Fin 3 → Fin 4) (hf : Function.Injective f)
      (hg : ∀ i, w (f i) ≠ 0) : 3 ≤ (diagonalPencil a b).rank := by
    rw [diagonalPencil, Matrix.rank_diagonal]
    simpa using Fintype.card_le_of_injective (fun i => (⟨f i,hg i⟩ : {j // w j ≠ 0}))
      (fun _ _ h => hf (congrArg Subtype.val h))
  by_cases ha : a = 0
  · have hb := hne.resolve_left (not_not_intro ha)
    apply lower ![1,2,3] (by decide)
    intro i
    fin_cases i <;> simp [w,ha,hb]
  by_cases hb : b = 0
  · apply lower ![0,2,3] (by decide)
    intro i
    fin_cases i <;> simp [w,ha,hb]
  by_cases hp : a+b = 0
  · have hm : a-b ≠ 0 := by
      intro hh
      exact ha (by linear_combination (hp+hh)/2)
    apply lower ![0,1,3] (by decide)
    intro i
    fin_cases i <;> simp [w,ha,hb,hm]
  · apply lower ![0,1,2] (by decide)
    intro i
    fin_cases i <;> simp [w,ha,hb,hp]

def diagonalMixedPencil : BilinearTensor.Tensor 4 4 2 :=
  ![diagonalPencil 1 0,diagonalPencil 0 1]

private def mixedPencilEval (T : BilinearTensor.Tensor n n 2) (w : Fin 2 → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  w 0 • BilinearTensor.slice T 0 + w 1 • BilinearTensor.slice T 1

private def mixedRankTwoDirection (n : ℕ) : Set (BilinearTensor.Tensor n n 2) :=
  {T | ∃ w : Fin 2 → ℂ, ‖w‖ = 1 ∧ (mixedPencilEval T w).rank ≤ 2}

private theorem isClosed_mixedRankTwoDirection (n : ℕ) : IsClosed (mixedRankTwoDirection n) := by
  let W := Metric.sphere (0 : Fin 2 → ℂ) 1
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (x : BilinearTensor.Tensor n n 2 × W) := mixedPencilEval x.1 x.2.val
  have hc : Continuous F := by
    apply continuous_matrix
    intro i j
    change Continuous (fun (x : BilinearTensor.Tensor n n 2 × W) =>
      x.2.val 0 * x.1 0 i j + x.2.val 1 * x.1 1 i j)
    have h (k : Fin 2) : Continuous (fun (x : BilinearTensor.Tensor n n 2 × W) => x.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have g (k : Fin 2) : Continuous (fun (x : BilinearTensor.Tensor n n 2 × W) => x.1 k i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply k).comp continuous_fst))
    exact ((h 0).mul (g 0)).add ((h 1).mul (g 1))
  have hclosed : IsClosed {x | (F x).rank ≤ 2} := by
    have he : {x | (F x).rank ≤ 2} =
        ⋂ a : Fin 3 → Fin n, ⋂ b : Fin 3 → Fin n, {x | ((F x).submatrix a b).det = 0} := by
      ext x
      simp [rank_le_iff_minors_zero]
    rw [he]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((hc.matrix_submatrix a b).matrix_det) continuous_const
  have hproj := isClosedMap_fst_of_compactSpace (X := BilinearTensor.Tensor n n 2) (Y := W) _
    hclosed
  convert hproj using 1
  ext T
  constructor
  · rintro ⟨w,hw,hr⟩
    exact ⟨⟨T,⟨w,by simpa [W,Metric.mem_sphere,dist_zero_right] using hw⟩⟩,hr,rfl⟩
  · rintro ⟨⟨_,w⟩,hr,rfl⟩
    exact ⟨w.val,by simp [W],hr⟩

private theorem actual_mixedRankTwoDirection (p : TupleProgram (n+n) 2 (Fin 2)) :
    BilinearTensor.tensorOfOutput p ∈ mixedRankTwoDirection n := by
  let T := BilinearTensor.tensorOfOutput p
  obtain ⟨c,M,hM,h⟩ := (actual_mixed_iff_rank_two T).1 ⟨p,rfl⟩
  have annihilator : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ w 0*c 0 1+w 1*c 1 1 = 0 := by
    by_cases hz : c 0 1 = 0 ∧ c 1 1 = 0
    · refine ⟨![1,0],fun he => ?_,by simp [hz.1]⟩
      have hh := congrFun he 0
      norm_num at hh
    · refine ⟨![c 1 1,-c 0 1],fun he => ?_,by simp; ring⟩
      have hh := congrFun he 0
      have hh' := congrFun he 1
      exact hz ⟨by simpa using hh',by simpa using hh⟩
  obtain ⟨w,hw,hz⟩ := annihilator
  have hpos := norm_pos_iff.mpr hw
  let z : ℂ := (‖w‖ : ℂ)⁻¹
  let v : Fin 2 → ℂ := z • w
  have hv : ‖v‖ = 1 := by
    simp only [v,norm_smul,z,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hpos.ne'
  refine ⟨v,hv,?_⟩
  have he : mixedPencilEval T v = (v 0*c 0 0 + v 1*c 1 0) • M 0 := by
    ext u k
    have ha : v 0*c 0 1+v 1*c 1 1 = 0 := by
      change (z*w 0)*c 0 1+(z*w 1)*c 1 1 = 0
      linear_combination z * hz
    change v 0 * T 0 u k + v 1 * T 1 u k = _ * M 0 u k
    rw [h 0,h 1,Fin.sum_univ_two,Fin.sum_univ_two]
    linear_combination M 1 u k * ha
  rw [he]
  by_cases hzero : v 0*c 0 0 + v 1*c 1 0 = 0
  · simp [hzero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hzero)]
    exact hM 0

/-- A normalized rank-two pencil direction persists in the mixed
Euclidean closure of the two-product image. The diagonal pencil has
no such direction. -/
theorem diagonalMixedPencil_not_border_two :
    diagonalMixedPencil ∉ closure (Set.range (@BilinearTensor.tensorOfOutput 4 4 2 2)) := by
  intro h
  have hm := closure_minimal
    (s := Set.range (@BilinearTensor.tensorOfOutput 4 4 2 2))
    (t := mixedRankTwoDirection 4)
    (by rintro _ ⟨p,rfl⟩; exact actual_mixedRankTwoDirection p)
    (isClosed_mixedRankTwoDirection 4) h
  obtain ⟨w,hw,hr⟩ := hm
  have he : mixedPencilEval diagonalMixedPencil w = diagonalPencil (w 0) (w 1) := by
    ext i j
    change (w 0 • diagonalPencil 1 0 + w 1 • diagonalPencil 0 1) i j = _
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [diagonalPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; ring
    · simp [diagonalPencil,Matrix.add_apply,Matrix.smul_apply,hij]
  have hn : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hz
    have hzero : w = 0 := by funext i; fin_cases i <;> first | exact hz.1 | exact hz.2
    simp [hzero] at hw
  rw [he] at hr
  have := diagonalPencil_rank_ge_three _ _ hn
  omega

private theorem diagonalMixedPencil_independent :
    LinearIndependent ℂ (fun i => Matrix.of (diagonalMixedPencil i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have ha := congrFun (congrFun hc 0) 0
  have hb := congrFun (congrFun hc 1) 1
  change (∑ j, c j • Matrix.of (diagonalMixedPencil j)) 0 0 = 0 at ha
  change (∑ j, c j • Matrix.of (diagonalMixedPencil j)) 1 1 = 0 at hb
  simp [Matrix.sum_apply,smul_eq_mul,diagonalMixedPencil,
    diagonalPencil,Fin.sum_univ_two] at ha hb
  fin_cases i <;> assumption

theorem diagonalMixedPencil_not_two :
    ¬ ∃ p : TupleProgram 8 2 (Fin 2), BilinearTensor.tensorOfOutput p = diagonalMixedPencil := by
  intro h
  have ht : Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun i => Matrix.of (diagonalMixedPencil i)))) = 2 := by
    simpa using finrank_span_eq_card diagonalMixedPencil_independent
  obtain ⟨M,hi,hM,he⟩ := (actual_mixed_iff_rank_two_basis diagonalMixedPencil ht).1 h
  have hm : M 0 ∈ Submodule.span ℂ (Set.range (fun i => Matrix.of (diagonalMixedPencil i))) :=
    he ▸ Submodule.subset_span (Set.mem_range_self 0)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
  have eq : M 0 = diagonalPencil (c 0) (c 1) := by
    rw [← hc, Fin.sum_univ_two]
    change c 0 • diagonalPencil 1 0 + c 1 • diagonalPencil 0 1 = _
    ext i j
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [diagonalPencil,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul]; ring
    · simp [diagonalPencil,Matrix.add_apply,Matrix.smul_apply,hij]
  have hn : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra! hz
    exact hi.ne_zero 0 (by simp [eq,diagonalPencil,hz.1,hz.2])
  have hr := hM 0
  rw [eq] at hr
  have := diagonalPencil_rank_ge_three _ _ hn
  omega

theorem diagonalMixedPencil_separated_four :
    diagonalMixedPencil ∈ BilinearTensor.costImage 4 4 2 4 := by
  classical
  let d : BilinearTensor.Decomposition 4 4 2 4 :=
    ⟨fun s => Pi.single s 1, fun s => Pi.single s 1,
      fun i s => diagonalMixedPencil i s s⟩
  refine ⟨d,funext fun i => funext fun u => funext fun v => ?_⟩
  by_cases huv : u = v
  · subst v
    simp [d,BilinearTensor.Decomposition.tensor,Pi.single_apply]
  · have hzero : diagonalMixedPencil i u v = 0 := by
      fin_cases i <;> simp [diagonalMixedPencil,diagonalPencil,huv]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hsu : u = s
    · have hsv : v ≠ s := fun he => huv (hsu.trans he.symm)
      simp [d,hsu,hsv]
    · simp [d,Pi.single_apply,hsu]

theorem diagonalMixedPencil_three :
    ∃ p : TupleProgram 8 3 (Fin 2), BilinearTensor.tensorOfOutput p = diagonalMixedPencil := by
  classical
  apply (actual_mixed_iff_rank_two (t := 3) diagonalMixedPencil).2
  let u : Fin 3 → Fin 4 := ![0,1,3]
  let v : Fin 3 → Fin 4 := ![2,2,3]
  let L (j : Fin 3) : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i a => ![(if i = u j then (1 : ℂ) else 0), (if i = v j then (1 : ℂ) else 0)] a
  let R (j : Fin 3) : Matrix (Fin 2) (Fin 4) ℂ :=
    fun a i => ![(if i = u j then (1 : ℂ) else 0), if j = 2 then 0 else (if i = v j then (1 : ℂ) else 0)] a
  refine ⟨![![1,0,1],![0,1,-1]],fun j => L j * R j,
    fun j => (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _),?_⟩
  intro i x y
  have entry (j : Fin 3) : (L j * R j) x y =
      (if x = u j then (1 : ℂ) else 0) * (if y = u j then (1 : ℂ) else 0) +
        (if x = v j then (1 : ℂ) else 0) * (if j = 2 then 0 else (if y = v j then (1 : ℂ) else 0)) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  change _ = ∑ j, ![![1,0,1],![0,1,-1]] i j * (L j * R j) x y
  simp_rw [entry]
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three, u,v,diagonalMixedPencil,diagonalPencil]

noncomputable def diagonalQuad (a b : ℂ) : Polynomials 4 :=
  ∑ j : Fin 4, (![a,b,a+b,a-b] j / 2) • ((X j : Polynomials 4) * X j)

private theorem diagonalQuad_homogeneous (a b : ℂ) : (diagonalQuad a b).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro j _
  rw [smul_eq_C_mul]
  exact ((isHomogeneous_X ℂ j).mul (isHomogeneous_X ℂ j)).C_mul _

private theorem diagonalQuad_polarization (a b : ℂ) :
    quadraticPolarization (diagonalQuad a b) = diagonalPencil a b := by
  ext i j
  rw [quadraticPolarization,homogeneousComponent_eq_self (diagonalQuad_homogeneous a b)]
  simp only [diagonalQuad,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [fun k => polarization_mul_linear (isHomogeneous_X ℂ k) (isHomogeneous_X ℂ k), eval_X]
  by_cases h : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simp [diagonalPencil]
      ring
    · intro k _ hk
      simp [hk]
    · simp
  · simp [diagonalPencil,Matrix.diagonal_apply_ne _ h,Pi.single_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all

private theorem diagonalQuad_linear (a b : ℂ) :
    diagonalQuad a b = a • diagonalQuad 1 0 + b • diagonalQuad 0 1 := by
  simp only [diagonalQuad, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  fin_cases j <;> norm_num <;> ring

/-- A pencil of homogeneous quadrics with four distinct exceptional
directions of rank three, and rank four away from them. -/
noncomputable def diagonalQuadraticPencil : Fin 2 → Polynomials 4 :=
  ![diagonalQuad 1 0,diagonalQuad 0 1]

private theorem diagonalQuadraticPencil_independent : LinearIndependent ℂ diagonalQuadraticPencil := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h j
  have hh : diagonalQuad (c 0) (c 1) = 0 := by
    rw [diagonalQuad_linear]
    simpa [Fin.sum_univ_two, diagonalQuadraticPencil] using h
  have hz : diagonalPencil (c 0) (c 1) = 0 := by
    rw [← diagonalQuad_polarization, hh]
    simp [quadraticPolarization]
  have ha := congrFun (congrFun hz 0) 0
  have hb := congrFun (congrFun hz 1) 1
  change diagonalPencil (c 0) (c 1) 0 0 = 0 at ha
  change diagonalPencil (c 0) (c 1) 1 1 = 0 at hb
  simp [diagonalPencil] at ha hb
  fin_cases j <;> assumption

theorem diagonalQuadraticPencil_not_two :
    ¬ ∃ p : TupleProgram 4 2 (Fin 2), p.output = diagonalQuadraticPencil := by
  intro h
  have hh (i : Fin 2) : (diagonalQuadraticPencil i).IsHomogeneous 2 := by
    fin_cases i <;> exact diagonalQuad_homogeneous _ _
  obtain ⟨g,hi,hg,he⟩ :=
    (quadratic_pencil_iff_rank_two_basis diagonalQuadraticPencil hh
      diagonalQuadraticPencil_independent).1 h
  have hm : g 0 ∈ Submodule.span ℂ (Set.range diagonalQuadraticPencil) :=
    he ▸ Submodule.subset_span (Set.mem_range_self 0)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
  have eq : g 0 = diagonalQuad (c 0) (c 1) := by
    rw [← hc,Fin.sum_univ_two,diagonalQuad_linear]
    rfl
  have hn : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra! hz
    exact hi.ne_zero 0 (by rw [eq,diagonalQuad_linear]; simp [hz.1,hz.2])
  have hr := (hg 0).2
  rw [eq,diagonalQuad_polarization] at hr
  have := diagonalPencil_rank_ge_three _ _ hn
  omega

theorem diagonalQuadraticPencil_three :
    ∃ p : TupleProgram 4 3 (Fin 2), p.output = diagonalQuadraticPencil := by
  have hf (i : Fin 2) : (diagonalQuadraticPencil i).totalDegree ≤ 2 := by
    fin_cases i <;> exact (diagonalQuad_homogeneous _ _).totalDegree_le
  apply (quadratic_tuple_iff_shared_factors _ hf).2
  let A : Fin 3 → Polynomials 4 := ![X 0 + C Complex.I * X 2, X 1 + C Complex.I * X 2, X 3]
  let B : Fin 3 → Polynomials 4 := ![X 0 - C Complex.I * X 2, X 1 - C Complex.I * X 2, X 3]
  refine ⟨A,B,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact (isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 2).C_mul _)
    · exact (isHomogeneous_X ℂ 1).add ((isHomogeneous_X ℂ 2).C_mul _)
    · exact isHomogeneous_X ℂ 3
  · intro j
    fin_cases j
    · exact (isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 2).C_mul _)
    · exact (isHomogeneous_X ℂ 1).sub ((isHomogeneous_X ℂ 2).C_mul _)
    · exact isHomogeneous_X ℂ 3
  · intro i
    have hi : (C Complex.I : Polynomials 4)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
    fin_cases i
    · refine ⟨![1/2,0,1/2],?_⟩
      change homogeneousComponent 2 (diagonalQuad 1 0) = _
      rw [homogeneousComponent_eq_self (diagonalQuad_homogeneous 1 0)]
      norm_num [diagonalQuad, A,B,Fin.sum_univ_succ, smul_eq_C_mul]
      linear_combination C (1/2 : ℂ) * ((X 2 : Polynomials 4)^2) * hi
    · refine ⟨![0,1/2,-1/2],?_⟩
      change homogeneousComponent 2 (diagonalQuad 0 1) = _
      rw [homogeneousComponent_eq_self (diagonalQuad_homogeneous 0 1)]
      norm_num [diagonalQuad,A,B,Fin.sum_univ_succ,smul_eq_C_mul]
      linear_combination C (1/2 : ℂ) * ((X 2 : Polynomials 4)^2) * hi

theorem diagonalQuadraticPencil_minimum :
    IsLeast {t | diagonalQuadraticPencil ∈ ExactOutput 4 t (Fin 2)} 3 := by
  refine ⟨diagonalQuadraticPencil_three,?_⟩
  intro t ht
  by_contra! hn
  apply diagonalQuadraticPencil_not_two
  exact exactOutput_mono 4 (Fin 2) (show t ≤ 2 by omega) ht

/-- Each output costs two in isolation. Their shared cost is three. -/
theorem diagonalQuadraticPencil_scalar_minimum (i : Fin 2) :
    IsLeast {t | ∃ p : TupleProgram 4 t Unit, p.output () = diagonalQuadraticPencil i} 2 := by
  have hf : (diagonalQuadraticPencil i).totalDegree ≤ 2 := by
    fin_cases i <;> exact (diagonalQuad_homogeneous _ _).totalDegree_le
  have hr : 3 ≤ (quadraticPolarization (diagonalQuadraticPencil i)).rank := by
    fin_cases i
    · change 3 ≤ (quadraticPolarization (diagonalQuad 1 0)).rank
      rw [diagonalQuad_polarization]
      exact diagonalPencil_rank_ge_three _ _ (Or.inl one_ne_zero)
    · change 3 ≤ (quadraticPolarization (diagonalQuad 0 1)).rank
      rw [diagonalQuad_polarization]
      exact diagonalPencil_rank_ge_three _ _ (Or.inr one_ne_zero)
  refine ⟨(quadratic_exact_iff_rank hf).2 ?_,fun t ht => ?_⟩
  · exact Matrix.rank_le_height _
  · have hb := (quadratic_exact_iff_rank hf).1 ht
    omega

/-- The observed mixed tensor can be compiled to actual separated
syntax with at most twice the product count of the unrestricted witness. -/
theorem actual_mixedCoefficient_separated (p : TupleProgram (m+n) t (Fin k)) :
    BilinearTensor.tensorOfOutput p ∈ BilinearTensor.costImage m n k (t+t) := by
  obtain ⟨c,a,b,h⟩ := actual_mixedCoefficient_decomposition p
  let d : BilinearTensor.Decomposition m n k (t+t) :=
    ⟨Fin.addCases (fun j u => a j (Fin.castAdd n u)) (fun j u => b j (Fin.castAdd n u)),
      Fin.addCases (fun j v => b j (Fin.natAdd m v)) (fun j v => a j (Fin.natAdd m v)),
      fun i => Fin.addCases (c i) (c i)⟩
  refine ⟨d, funext fun i => funext fun u => funext fun v => ?_⟩
  rw [h]
  simp only [d, BilinearTensor.Decomposition.tensor, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The observed mixed tensor of any limit of unrestricted programs
satisfies the square slice equation at side length twice the budget. -/
theorem actual_border_mixed_adjugate {c : Fin k × DegreeBox ((t+t)+(t+t)) ambient → ℂ}
    (hbox : 2 ≤ 2 ^ ambient)
    (hc : c ∈ closure (Set.range (fun p : TupleProgram ((t+t)+(t+t)) t (Fin k) =>
      fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e)))
    (a b d : Fin k) :
    let T (i : Fin k) : Matrix (Fin (t+t)) (Fin (t+t)) ℂ :=
      BilinearTensor.decodeTensor hbox c i
    T b * (T a).adjugate * T d = T d * (T a).adjugate * T b := by
  apply BilinearTensor.border_slice_adjugate_commute _ a b d
  let decode (x : Fin k × DegreeBox ((t+t)+(t+t)) ambient → ℂ) :
      BilinearTensor.Tensor (t+t) (t+t) k := BilinearTensor.decodeTensor hbox x
  change decode c ∈ _
  have hcont : Continuous decode := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    exact continuous_apply _
  apply closure_mono _ (hcont.continuousWithinAt.mem_closure_image hc)
  rintro _ ⟨_, ⟨p,rfl⟩, rfl⟩
  convert actual_mixedCoefficient_separated p using 1
  funext i u v
  simp [decode, BilinearTensor.decodeTensor, coefficientsInBox, BilinearTensor.tensorOfOutput]

/-- A full-rank base slice with two noncommuting matrix units. -/
def noncommutingSlices : BilinearTensor.Tensor 6 6 3 :=
  ![(1 : Matrix (Fin 6) (Fin 6) ℂ), Matrix.single 0 1 1, Matrix.single 1 0 1]

private theorem noncommutingSlices_violates :
    BilinearTensor.slice noncommutingSlices 1 *
      (BilinearTensor.slice noncommutingSlices 0).adjugate *
      BilinearTensor.slice noncommutingSlices 2 ≠
    BilinearTensor.slice noncommutingSlices 2 *
      (BilinearTensor.slice noncommutingSlices 0).adjugate *
      BilinearTensor.slice noncommutingSlices 1 := by
  intro he
  change (Matrix.single 0 1 1 : Matrix (Fin 6) (Fin 6) ℂ) * (1 : Matrix (Fin 6) (Fin 6) ℂ).adjugate *
      Matrix.single 1 0 1 = Matrix.single 1 0 1 * (1 : Matrix (Fin 6) (Fin 6) ℂ).adjugate *
      Matrix.single 0 1 1 at he
  simp only [Matrix.adjugate_one, Matrix.single_mul_single_same, mul_one] at he
  have hz := congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A 0 0) he
  norm_num [Matrix.single] at hz

theorem noncommutingSlices_not_actual_border (hbox : 2 ≤ 2 ^ ambient) :
    BilinearTensor.encodeTensor ambient noncommutingSlices ∉
      closure (Set.range (fun p : TupleProgram 12 3 (Fin 3) =>
        fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e)) := by
  intro h
  have he := actual_border_mixed_adjugate (t := 3) hbox h 0 1 2
  simp only [BilinearTensor.decodeTensor_encodeTensor] at he
  exact noncommutingSlices_violates he

theorem noncommutingSlices_not_mixed_border :
    noncommutingSlices ∉ closure (Set.range
      (@BilinearTensor.tensorOfOutput 6 6 3 3)) := by
  intro h
  apply noncommutingSlices_violates
  exact BilinearTensor.border_slice_adjugate_commute
    (closure_mono (by rintro _ ⟨p,rfl⟩; exact actual_mixedCoefficient_separated p) h) 0 1 2

theorem noncommutingSlices_flattening_ranks :
    (show Matrix (Fin 3) (Fin 6 × Fin 6) ℂ from
      fun a ij => noncommutingSlices a ij.1 ij.2).rank = 3 ∧
    (show Matrix (Fin 6) (Fin 3 × Fin 6) ℂ from
      fun i aj => noncommutingSlices aj.1 i aj.2).rank = 6 ∧
    (show Matrix (Fin 6) (Fin 3 × Fin 6) ℂ from
      fun j ai => noncommutingSlices ai.1 ai.2 j).rank = 6 := by
  let A : Matrix (Fin 3) (Fin 6 × Fin 6) ℂ := fun a ij => noncommutingSlices a ij.1 ij.2
  let L : Matrix (Fin 6) (Fin 3 × Fin 6) ℂ := fun i aj => noncommutingSlices aj.1 i aj.2
  let R : Matrix (Fin 6) (Fin 3 × Fin 6) ℂ := fun j ai => noncommutingSlices ai.1 ai.2 j
  let cols : Fin 3 → Fin 6 × Fin 6 := ![(0,0),(0,1),(1,0)]
  have ha : A.submatrix id cols = 1 := by
    ext i j
    change A i (cols j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, cols, noncommutingSlices, Matrix.single, Matrix.one_apply]
  have hl : L.submatrix id (fun j => (0,j)) = 1 := by
    ext i j
    rfl
  have hr : R.submatrix id (fun i => (0,i)) = 1 := by
    ext i j
    change (1 : Matrix (Fin 6) (Fin 6) ℂ) j i = (1 : Matrix (Fin 6) (Fin 6) ℂ) i j
    simp [Matrix.one_apply, eq_comm]
  refine ⟨le_antisymm (by simpa using Matrix.rank_le_card_height A) ?_,
    le_antisymm (by simpa using Matrix.rank_le_card_height L) ?_,
    le_antisymm (by simpa using Matrix.rank_le_card_height R) ?_⟩
  · simpa [ha] using Matrix.rank_submatrix_le A id cols
  · simpa [hl] using Matrix.rank_submatrix_le L id (fun j => (0,j))
  · simpa [hr] using Matrix.rank_submatrix_le R id (fun i => (0,i))

/-- The coefficient image in a common box, allowing arbitrary intermediate
degrees. The ambient box can differ from the budget's full support. -/
def programBoxImage (r t ambient : ℕ) (ι : Type) : Set (ι × DegreeBox r ambient → ℂ) :=
  Set.range (fun p : TupleProgram r t ι =>
    fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e)

def lowDegreeBoxImage (r t ambient : ℕ) (ι : Type) : Set (ι × DegreeBox r ambient → ℂ) :=
  (fun p : TupleProgram r t ι =>
    fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e) ''
      {p | ∀ i, (p.output i).totalDegree ≤ 2}

def truncateBox (c : ι × DegreeBox r ambient → ℂ) : ι × DegreeBox r ambient → ℂ :=
  fun ie => if (boxExponent ie.2).degree ≤ 2 then c ie else 0

theorem continuous_truncateBox : Continuous (@truncateBox ι r ambient) := by
  apply continuous_pi
  intro ie
  by_cases h : (boxExponent ie.2).degree ≤ 2
  · simpa [truncateBox,h] using
      (continuous_apply ie : Continuous (fun c : ι × DegreeBox r ambient → ℂ => c ie))
  · simpa [truncateBox,h] using
      (continuous_const : Continuous (fun _ : ι × DegreeBox r ambient → ℂ => (0 : ℂ)))

theorem truncateBox_image (r t ambient : ℕ) (ι : Type) :
    truncateBox '' programBoxImage r t ambient ι = lowDegreeBoxImage r t ambient ι := by
  ext c
  constructor
  · rintro ⟨_, ⟨p,rfl⟩,rfl⟩
    obtain ⟨q,hq⟩ := truncateTwo_attainable p
    refine ⟨q,fun i => ?_,?_⟩
    · rw [hq]
      exact truncateTwo_degree _
    · funext ⟨i,e⟩
      simp [hq, coefficientsInBox, truncateTwo_coeff, truncateBox]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_, ⟨p,rfl⟩,?_⟩
    funext ⟨i,e⟩
    change (if (boxExponent e).degree ≤ 2 then (p.output i).coeff (boxExponent e) else 0) =
      (p.output i).coeff (boxExponent e)
    rw [← truncateTwo_coeff]
    exact congrArg (fun f : Polynomials r => f.coeff (boxExponent e)) (degree_two_split (hp i)).symm

theorem lowDegree_border_iff {c : ι × DegreeBox r ambient → ℂ} (hc : truncateBox c = c) :
    c ∈ closure (programBoxImage r t ambient ι) ↔ c ∈ closure (lowDegreeBoxImage r t ambient ι) := by
  constructor
  · intro h
    have he := continuous_truncateBox.continuousWithinAt.mem_closure_image h
    simpa only [hc,truncateBox_image] using he
  · have hsub : lowDegreeBoxImage r t ambient ι ⊆ programBoxImage r t ambient ι := by
      rintro _ ⟨p,_,rfl⟩
      exact ⟨p,rfl⟩
    intro h
    exact closure_mono hsub h

theorem lowDegree_tuple_border_iff (f : ι → Polynomials r) (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (fun (i,e) => coefficientsInBox (ambient := ambient) (f i) e) ∈
      closure (programBoxImage r t ambient ι) ↔
    (fun (i,e) => coefficientsInBox (ambient := ambient) (f i) e) ∈
      closure (lowDegreeBoxImage r t ambient ι) := by
  apply lowDegree_border_iff
  funext ⟨i,e⟩
  change (if (boxExponent e).degree ≤ 2 then (f i).coeff (boxExponent e) else 0) = _
  rw [← truncateTwo_coeff]
  exact congrArg (fun q : Polynomials r => q.coeff (boxExponent e)) (degree_two_split (hf i)).symm

/-- A fixed change of output weights acts continuously on the common
coefficient box and preserves the product budget. -/
def mixBox [Fintype ι] (A : Matrix κ ι ℂ) (c : ι × DegreeBox r ambient → ℂ) :
    κ × DegreeBox r ambient → ℂ := fun je => ∑ i, A je.1 i * c (i,je.2)

theorem programBox_border_mix [Fintype ι] (A : Matrix κ ι ℂ)
    {c : ι × DegreeBox r ambient → ℂ} (hc : c ∈ closure (programBoxImage r t ambient ι)) :
    mixBox A c ∈ closure (programBoxImage r t ambient κ) := by
  have hcont : Continuous (mixBox (r := r) (ambient := ambient) A) := by
    apply continuous_pi
    intro je
    change Continuous (fun c : ι × DegreeBox r ambient → ℂ => ∑ i, A je.1 i * c (i,je.2))
    fun_prop
  apply closure_mono _ (hcont.continuousWithinAt.mem_closure_image hc)
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  refine ⟨mixReadouts p A,?_⟩
  funext ⟨j,e⟩
  simp [mixBox,mixReadouts_output,mix,coefficientsInBox,smul_eq_mul]

theorem programBox_border_mix_iff [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B*A = 1)
    (c : ι × DegreeBox r ambient → ℂ) :
    mixBox A c ∈ closure (programBoxImage r t ambient κ) ↔
      c ∈ closure (programBoxImage r t ambient ι) := by
  constructor
  · intro h
    have hcomp : mixBox B (mixBox A c) = c := by
      funext ⟨i,e⟩
      calc
        _ = ∑ j, (B*A) i j * c (j,e) := by
          simp only [mixBox,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
          exact Finset.sum_comm
        _ = _ := by rw [hBA]; simp [Matrix.one_apply]
    simpa only [hcomp] using programBox_border_mix B h
  · exact fun h => programBox_border_mix A h

/-- The input blocks must be disjoint to interpret this restriction as
mixed coefficients. The matrix rank inequality itself needs no restriction. -/
theorem mixedQuadratic_rank_le [Fintype ι] [Fintype L] [Fintype R]
    (p : TupleProgram r t ι) (left : L → Fin r) (right : R → Fin r) :
    (show Matrix L (ι × R) ℂ from
      fun u iv => quadraticPolarization (p.output iv.1) (left u) (right iv.2)).rank ≤ 2 * t := by
  classical
  obtain ⟨c, a, b, h⟩ := mixedQuadratic_decomposition p left right
  let A : Matrix L (Fin t ⊕ Fin t) ℂ :=
    fun u => Sum.elim (fun j => a j (left u)) (fun j => b j (left u))
  let B : Matrix (Fin t ⊕ Fin t) (ι × R) ℂ :=
    fun j iv => Sum.elim (fun k => c iv.1 k * b k (right iv.2))
      (fun k => c iv.1 k * a k (right iv.2)) j
  have hm : (show Matrix L (ι × R) ℂ from
      fun u iv => quadraticPolarization (p.output iv.1) (left u) (right iv.2)) = A * B := by
    ext u iv
    rw [h, Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change _ = a j (left u) * (c iv.1 j * b j (right iv.2)) +
      b j (left u) * (c iv.1 j * a j (right iv.2))
    ring
  rw [hm]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa [two_mul] using Matrix.rank_le_card_width A)

/-- Polarization computed from the quadratic part of a fixed finite coefficient box. -/
def jointBoxPolarization (c : ι × DegreeBox r ambient → ℂ) (i : ι) :
    Matrix (Fin r) (Fin r) ℂ :=
  polarMatrix (fun z => eval (fun e => c (i,e)) (quadraticBoxEval z))

theorem jointBoxPolarization_eq (hbox : 2 ≤ 2 ^ ambient) (f : ι → Polynomials r) (i : ι) :
    jointBoxPolarization (fun (k,e) => coefficientsInBox (ambient := ambient) (f k) e) i =
      quadraticPolarization (f i) := by
  have he (z : Fin r → ℂ) : eval (coefficientsInBox (ambient := ambient) (f i)) (quadraticBoxEval z) =
      eval z (homogeneousComponent 2 (f i)) := by
    rw [← boxEval_polynomial (t := ambient)
      ((homogeneousComponent_isHomogeneous 2 (f i)).totalDegree_le.trans hbox) z]
    unfold quadraticBoxEval boxEval
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : (boxExponent e).degree = 2 <;>
      simp [h, coefficientsInBox, coeff_homogeneousComponent]
  unfold jointBoxPolarization quadraticPolarization
  exact congrArg polarMatrix (funext he)

theorem continuous_jointBoxPolarization (i : ι) (u v : Fin r) :
    Continuous (fun c : ι × DegreeBox r ambient → ℂ => jointBoxPolarization c i u v) := by
  simp only [jointBoxPolarization, polarMatrix, eval_eq]
  fun_prop

/-- All output-flattening minors of size t + 1 vanish on the Euclidean
closure of the actual budgeted image in any fixed box containing degree two. -/
theorem jointQuadratic_border_minor [Fintype ι] (hbox : 2 ≤ 2 ^ ambient)
    {c : ι × DegreeBox r ambient → ℂ}
    (hc : c ∈ closure (Set.range (fun p : TupleProgram r t ι =>
      fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e)))
    (rows : Fin (t+1) → ι) (cols : Fin (t+1) → Fin r × Fin r) :
    (show Matrix (Fin (t+1)) (Fin (t+1)) ℂ from
      fun i j => jointBoxPolarization c (rows i) (cols j).1 (cols j).2).det = 0 := by
  let minor (x : ι × DegreeBox r ambient → ℂ) : Matrix (Fin (t+1)) (Fin (t+1)) ℂ :=
    fun i j => jointBoxPolarization x (rows i) (cols j).1 (cols j).2
  change (minor c).det = 0
  have hcont : Continuous (fun x => (minor x).det) :=
    (continuous_matrix fun i j => continuous_jointBoxPolarization (rows i) (cols j).1 (cols j).2).matrix_det
  apply closure_minimal _ (isClosed_eq hcont continuous_const) hc
  rintro _ ⟨p, rfl⟩
  change (minor _).det = 0
  have hm : minor (fun (i,e) => coefficientsInBox (ambient := ambient) (p.output i) e) =
      (jointQuadratic p.output).submatrix rows cols := by
    ext i j
    exact congrFun (congrFun (jointBoxPolarization_eq hbox p.output (rows i)) (cols j).1) (cols j).2
  rw [hm]
  by_contra h
  have hr := (Matrix.rank_submatrix_le (jointQuadratic p.output) rows cols).trans
    (jointQuadratic_rank_le p)
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hr
  omega


def slotChart (r t : ℕ) (ι : Type) (x : Slot r t ι → ℂ) : ι × DegreeBox r t → ℂ :=
  coordinates (tupleOfSlots x)

theorem slotChart_apply (x : Slot r t ι → ℂ) (i : ι) (e : DegreeBox r t) :
    slotChart r t ι x (i,e) = eval x ((universalOutput r t ι i).coeff (boxExponent e)) := by
  simp only [slotChart, coordinates, output_coefficient_polynomial, slotValue_tupleOfSlots]

theorem continuous_slotChart (r t : ℕ) (ι : Type) : Continuous (slotChart r t ι) := by
  apply continuous_pi
  rintro ⟨i,e⟩
  simp_rw [slotChart_apply, eval_eq]
  fun_prop

/-- Closed bounded boxes in the actual coefficient slots produce closed
attainable images, with no restriction on the degrees of intermediate gates. -/
theorem isCompact_boundedSlotImage (r t : ℕ) (ι : Type) (M : ℝ) :
    IsCompact (slotChart r t ι '' Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) M)) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall _ _).image (continuous_slotChart r t ι)

theorem border_nonattainment_eventually_exceeds_slots
    {c : ι × DegreeBox r t → ℂ} (hc : c ∉ exactCoordinates r t ι)
    (p : ℕ → TupleProgram r t ι)
    (hlim : Filter.Tendsto (fun n => coordinates (p n)) Filter.atTop (𝓝 c)) (M : ℝ) :
    ∀ᶠ n in Filter.atTop, ∃ k, M < ‖slotValue (p n) k‖ := by
  let S := slotChart r t ι '' Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) M)
  have hclosed : IsClosed S := (isCompact_boundedSlotImage r t ι M).isClosed
  have hnot : c ∉ S := by
    rintro ⟨x, _, rfl⟩
    exact hc ⟨tupleOfSlots x, rfl⟩
  filter_upwards [hlim (hclosed.isOpen_compl.mem_nhds hnot)] with n hn
  by_contra! hbounded
  apply hn
  refine ⟨slotValue (p n), ?_, ?_⟩
  · intro k _
    simpa [Metric.mem_closedBall, dist_zero_right] using hbounded k
  · funext ie
    rcases ie with ⟨i,e⟩
    rw [slotChart_apply]
    exact (output_coefficient_polynomial (p n) i (boxExponent e)).symm

/-- A natural index for the largest magnitude of an actual coefficient
slot, at fixed product count. -/
def slotHeight [Fintype ι] (p : TupleProgram r t ι) : ℕ :=
  Finset.univ.sup (fun k => Nat.ceil ‖slotValue p k‖)

/-- An integer height cap is equivalent to the individual raw slot bounds. -/
theorem slotHeight_le_iff [Fintype ι] (p : TupleProgram r t ι) (n : ℕ) :
    slotHeight p ≤ n ↔ ∀ k, ‖slotValue p k‖ ≤ (n : ℝ) := by
  simp [slotHeight, Finset.sup_le_iff, Nat.ceil_le]

/-- Outputs attainable using only slots of magnitude at most the given height. -/
def boundedCoordinates [Fintype ι] (n : ℕ) : Set (ι × DegreeBox r t → ℂ) :=
  coordinates '' {p : TupleProgram r t ι | slotHeight p ≤ n}

theorem isCompact_boundedCoordinates [Fintype ι] (n : ℕ) :
    IsCompact (boundedCoordinates (r := r) (t := t) (ι := ι) n) := by
  convert isCompact_boundedSlotImage r t ι n using 1
  ext c
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨slotValue p, ?_, ?_⟩
    · intro k _
      simpa [Metric.mem_closedBall, dist_zero_right] using (slotHeight_le_iff p n).mp hp k
    · funext ⟨i,e⟩
      rw [slotChart_apply]
      exact (output_coefficient_polynomial p i (boxExponent e)).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨tupleOfSlots x, (slotHeight_le_iff _ _).2 fun k => ?_, rfl⟩
    simpa [slotValue_tupleOfSlots, Metric.mem_closedBall, dist_zero_right] using
      hx k (Set.mem_univ k)

theorem boundedCoordinates_nonempty [Fintype ι] (n : ℕ) :
    (boundedCoordinates (r := r) (t := t) (ι := ι) n).Nonempty :=
  ⟨_, tupleOfSlots 0, (slotHeight_le_iff _ _).2 (by simp [slotValue_tupleOfSlots]), rfl⟩

/-- Best attainable error in the finite coefficient sup norm at a fixed slot height. -/
def boundedSlotError [Fintype ι] (n : ℕ) (c : ι × DegreeBox r t → ℂ) : ℝ :=
  Metric.infDist c (boundedCoordinates n)

theorem boundedSlotError_attained [Fintype ι] (n : ℕ) (c : ι × DegreeBox r t → ℂ) :
    ∃ p : TupleProgram r t ι, slotHeight p ≤ n ∧
      boundedSlotError n c = dist c (coordinates p) := by
  obtain ⟨_, ⟨p,hp,rfl⟩, he⟩ :=
    (isCompact_boundedCoordinates (r := r) (t := t) (ι := ι) n).exists_infDist_eq_dist
      (boundedCoordinates_nonempty n) c
  exact ⟨p,hp,he⟩

theorem boundedSlotError_le_iff [Fintype ι] (n : ℕ) (c : ι × DegreeBox r t → ℂ) (ε : ℝ) :
    boundedSlotError n c ≤ ε ↔
      ∃ p : TupleProgram r t ι, slotHeight p ≤ n ∧ dist c (coordinates p) ≤ ε := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := boundedSlotError_attained n c
    exact ⟨p,hp,he ▸ h⟩
  · rintro ⟨p,hp,he⟩
    exact (Metric.infDist_le_dist_of_mem (show coordinates p ∈ boundedCoordinates n from
      ⟨p,hp,rfl⟩)).trans he

theorem boundedSlotError_antitone [Fintype ι] (c : ι × DegreeBox r t → ℂ) :
    Antitone (fun n => boundedSlotError n c) := by
  intro n m hnm
  exact Metric.infDist_le_infDist_of_subset
    (by rintro _ ⟨p,hp,rfl⟩; exact ⟨p,hp.trans hnm,rfl⟩) (boundedCoordinates_nonempty n)

theorem boundedSlotError_pos [Fintype ι] (n : ℕ) {c : ι × DegreeBox r t → ℂ}
    (hc : c ∉ exactCoordinates r t ι) : 0 < boundedSlotError n c := by
  obtain ⟨p,_,hp⟩ := boundedSlotError_attained n c
  rw [hp, dist_pos]
  exact fun he => hc ⟨p,he.symm⟩

theorem mem_border_iff_boundedSlotError [Fintype ι] (c : ι × DegreeBox r t → ℂ) :
    c ∈ euclideanBorder r t ι ↔ ∀ ε > 0, ∃ n, boundedSlotError n c ≤ ε := by
  change c ∈ closure (Set.range (@coordinates r t ι)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨_, ⟨p,rfl⟩,hp⟩ := h ε he
    exact ⟨slotHeight p, (boundedSlotError_le_iff _ _ _).2 ⟨p,le_rfl,hp.le⟩⟩
  · intro h ε he
    obtain ⟨n,hn⟩ := h (ε/2) (half_pos he)
    obtain ⟨p,_,hp⟩ := (boundedSlotError_le_iff n c _).1 hn
    exact ⟨coordinates p, ⟨p,rfl⟩, hp.trans_lt (half_lt_self he)⟩

private theorem slot_eval_smul (z : ℂ) (a : AffineForm r t) (v : Fin t → Polynomials r) :
    (z • a).eval v = z • a.eval v := by
  simp [AffineForm.eval, smul_smul, Finset.smul_sum, Pi.smul_apply]

/-- Reciprocal operand scaling changes the two last-stage forms and preserves
the whole register vector, so it also preserves every unmodified readout. -/
theorem scale_last_registers (p : Program r t) (a b : AffineForm r t)
    {z : ℂ} (hz : z ≠ 0) :
    (p.push (z • a) (z⁻¹ • b)).registers = (p.push a b).registers := by
  simp only [Program.registers, slot_eval_smul, smul_eq_C_mul]
  congr 1
  calc
    _ = C (z * z⁻¹) * (a.eval p.registers * b.eval p.registers) := by rw [map_mul]; ring
    _ = _ := by simp [mul_inv_cancel₀ hz]

theorem scale_last_slots (p : Program r t) (a b : AffineForm r t) (z : ℂ)
    (g : ι → AffineForm r (t+1)) (k : Fin (1 + (r+t))) :
    let q : TupleProgram r (t+1) ι := ⟨p.push (z • a) (z⁻¹ • b),g⟩
    slotValue q (.inl ⟨Fin.last t,false,k⟩) = z * a k ∧
      slotValue q (.inl ⟨Fin.last t,true,k⟩) = z⁻¹ * b k := by
  simp [slotValue, operands, Fin.lastCases_last, Pi.smul_apply]

theorem exactCoordinates_unbounded_witnesses [Fintype ι]
    {c : ι × DegreeBox r (t+1) → ℂ} (hc : c ∈ exactCoordinates r (t+1) ι) (n : ℕ) :
    ∃ q : TupleProgram r (t+1) ι, coordinates q = c ∧ n < slotHeight q := by
  obtain ⟨⟨p,g⟩,rfl⟩ := hc
  cases p with
  | push p a b =>
    by_cases hb : b = 0
    · subst b
      let z : ℂ := ((n : ℝ) + 1 : ℝ)
      let q : TupleProgram r (t+1) ι := ⟨p.push (fun _ => z) 0,g⟩
      have hr : q.program.registers = (p.push a 0).registers := by
        simp [q, Program.registers, AffineForm.eval]
      refine ⟨q, ?_, lt_of_not_ge fun hn => ?_⟩
      · funext ⟨i,e⟩
        change (AffineForm.eval (g i) q.program.registers).coeff _ =
          (AffineForm.eval (g i) (p.push a 0).registers).coeff _
        rw [hr]
      · have he := (slotHeight_le_iff q n).1 hn (.inl ⟨Fin.last t,false,0⟩)
        have hzn : ‖z‖ = (n : ℝ)+1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp only [q, slotValue, operands, Fin.lastCases_last] at he
        rw [hzn] at he
        linarith
    · obtain ⟨k,hk⟩ : ∃ k, b k ≠ 0 := by
        by_contra! h
        exact hb (funext h)
      let x : ℝ := ((n : ℝ)+1)/‖b k‖
      have hx : 0 < x := by dsimp [x]; positivity
      have hz : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      let q : TupleProgram r (t+1) ι := ⟨p.push ((x : ℂ)⁻¹ • a) ((x : ℂ) • b),g⟩
      have hr : q.program.registers = (p.push a b).registers := by
        simpa only [inv_inv] using scale_last_registers p a b (inv_ne_zero hz)
      refine ⟨q, ?_, lt_of_not_ge fun hn => ?_⟩
      · funext ⟨i,e⟩
        change (AffineForm.eval (g i) q.program.registers).coeff _ =
          (AffineForm.eval (g i) (p.push a b).registers).coeff _
        rw [hr]
      · have he := (slotHeight_le_iff q n).1 hn (.inl ⟨Fin.last t,true,k⟩)
        simp only [q, slotValue, operands, Fin.lastCases_last, Pi.smul_apply, smul_eq_mul] at he
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le] at he
        dsimp [x] at he
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk)] at he
        linarith

theorem exactCoordinates_mem_slotEscape [Fintype ι]
    {c : ι × DegreeBox r (t+1) → ℂ} (hc : c ∈ exactCoordinates r (t+1) ι) :
    c ∈ CRT.Escape.locus (@coordinates r (t+1) ι) slotHeight := by
  apply (CRT.Escape.mem_locus_iff _ _ _).mpr
  intro U _ hU n
  obtain ⟨q,rfl,hq⟩ := exactCoordinates_unbounded_witnesses hc n
  exact ⟨q,hU,hq⟩

theorem boundedSlotError_zero_iff [Fintype ι] (n : ℕ) (c : ι × DegreeBox r t → ℂ) :
    boundedSlotError n c = 0 ↔ c ∈ boundedCoordinates n :=
  ((isCompact_boundedCoordinates (r := r) (t := t) (ι := ι) n).isClosed.mem_iff_infDist_zero
    (boundedCoordinates_nonempty n)).symm

/-- Zero slots give an exact point with zero intrinsic error and
arbitrarily high witnesses at each positive product budget. -/
theorem zero_slotChart_control [Fintype ι] :
    boundedSlotError 0 (slotChart r (t+1) ι 0) = 0 ∧
      slotChart r (t+1) ι 0 ∈ CRT.Escape.locus (@coordinates r (t+1) ι) slotHeight := by
  constructor
  · exact (boundedSlotError_zero_iff _ _).2
      ⟨tupleOfSlots 0, (slotHeight_le_iff _ _).2 (by simp [slotValue_tupleOfSlots]), rfl⟩
  · exact exactCoordinates_mem_slotEscape ⟨tupleOfSlots 0,rfl⟩

/-- Every genuine border point is in all high-slot-height tails at the
same fixed product count. Exact points may also be in those tails. -/
theorem border_mem_slotEscape [Fintype ι] {c : ι × DegreeBox r t → ℂ}
    (hc : c ∈ euclideanBorder r t ι) (hn : c ∉ exactCoordinates r t ι) :
    c ∈ CRT.Escape.locus (@coordinates r t ι) slotHeight := by
  apply (CRT.Escape.mem_locus_iff _ _ _).mpr
  intro U hU hcU n
  let S := slotChart r t ι '' Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) n)
  have hnot : c ∉ S := by
    rintro ⟨x, _, rfl⟩
    exact hn ⟨tupleOfSlots x,rfl⟩
  have hS : IsClosed S := (isCompact_boundedSlotImage r t ι n).isClosed
  obtain ⟨_, hy, p, rfl⟩ := (mem_closure_iff.mp hc) (U ∩ Sᶜ)
    (hU.inter hS.isOpen_compl) ⟨hcU,hnot⟩
  refine ⟨p,hy.1,lt_of_not_ge fun hp => hy.2 ?_⟩
  refine ⟨slotValue p, ?_, ?_⟩
  · intro k _
    simpa [Metric.mem_closedBall, dist_zero_right] using (slotHeight_le_iff p n).mp hp k
  · funext ie
    rcases ie with ⟨i,e⟩
    rw [slotChart_apply]
    exact (output_coefficient_polynomial p i (boxExponent e)).symm

/-- Raw slot escape coincides with the entire border at positive budget. -/
theorem slotEscape_eq_border [Fintype ι] :
    CRT.Escape.locus (@coordinates r (t+1) ι) slotHeight = euclideanBorder r (t+1) ι := by
  apply Set.Subset.antisymm
  · intro c hc
    have h := Set.mem_iInter.mp hc 0
    exact closure_mono (by rintro _ ⟨p,_,rfl⟩; exact ⟨p,rfl⟩) h
  · exact closure_minimal (fun _ h => exactCoordinates_mem_slotEscape h)
      (CRT.Escape.isClosed_locus _ _)

/-- This unrestricted witness realizes the two slices of W after mixed
extraction. Its first output also has nonzero pure-block terms. -/
def projectedW : TupleProgram 4 2 (Fin 2) :=
  ⟨(Program.empty.push (inputForm 0 0) (inputForm 0 2)).push
      (inputForm 1 0 + inputForm 1 2) (inputForm 1 1 + inputForm 1 3),
    fun i => registerForm i⟩

theorem projectedW_outputs :
    projectedW.output 0 = ((X 0 : Polynomials 4) + X 2) * (X 1 + X 3) ∧
    projectedW.output 1 = (X 0 : Polynomials 4) * X 2 := by
  simp [projectedW, TupleProgram.output, Program.output, Program.registers]

private def unitVec (i : Fin 4) : Fin 4 → ℂ := Pi.single i 1

private theorem projectedW_formulas (u v : Fin 4) :
    quadraticPolarization (projectedW.output 0) u v =
      (unitVec 0 u + unitVec 2 u) * (unitVec 1 v + unitVec 3 v) +
      (unitVec 1 u + unitVec 3 u) * (unitVec 0 v + unitVec 2 v) ∧
    quadraticPolarization (projectedW.output 1) u v =
      unitVec 0 u * unitVec 2 v + unitVec 2 u * unitVec 0 v := by
  have h (i : Fin 4) := isHomogeneous_X ℂ i
  have h₀ := (h 0).add (h 2)
  have h₁ := (h 1).add (h 3)
  constructor
  · rw [projectedW_outputs.1, quadraticPolarization, homogeneousComponent_eq_self (h₀.mul h₁),
      polarization_mul_linear h₀ h₁]
    simp [unitVec, Pi.single_apply, eq_comm]
  · rw [projectedW_outputs.2, quadraticPolarization, homogeneousComponent_eq_self ((h 0).mul (h 2)),
      polarization_mul_linear (h 0) (h 2)]
    simp [unitVec, Pi.single_apply, eq_comm]

theorem projectedW_tensor : BilinearTensor.tensorOfOutput projectedW = BilinearTensor.W := by
  funext a i j
  have huv : Fin.castAdd 2 i ≠ Fin.natAdd 2 j := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  change (projectedW.output a).coeff (BilinearTensor.crossExponent i j) = _
  rw [BilinearTensor.crossExponent, ← quadraticPolarization_offDiagonal _ huv]
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · rw [(projectedW_formulas _ _).1]
    fin_cases i <;> fin_cases j <;> norm_num [BilinearTensor.W, unitVec, Pi.single_apply, Fin.ext_iff]
  · rw [(projectedW_formulas _ _).2]
    fin_cases i <;> fin_cases j <;> norm_num [BilinearTensor.W, unitVec, Pi.single_apply, Fin.ext_iff]

theorem projectedW_has_pure_term :
    (projectedW.output 0).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
  rw [← quadraticPolarization_offDiagonal _ (by decide : (0 : Fin 4) ≠ 1),
    (projectedW_formulas _ _).1]
  norm_num [unitVec, Pi.single_apply, Fin.ext_iff]

theorem projectedW_lower_bound (p : TupleProgram 4 t (Fin 2))
    (h : BilinearTensor.tensorOfOutput p = BilinearTensor.W) : 2 ≤ t := by
  classical
  let cols : Fin 2 → Fin 4 × Fin 4 := ![(0,3),(0,2)]
  let M := (jointQuadratic p.output).submatrix id cols
  have he : M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases j
    · have hm : (0 : Fin 4) ≠ 3 := by decide
      change quadraticPolarization (p.output i) 0 3 = _
      rw [quadraticPolarization_offDiagonal _ hm]
      change BilinearTensor.tensorOfOutput (m := 2) (n := 2) p i 0 1 = _
      rw [h]
      fin_cases i <;> norm_num [BilinearTensor.W, Matrix.one_apply]
    · have hm : (0 : Fin 4) ≠ 2 := by decide
      change quadraticPolarization (p.output i) 0 2 = _
      rw [quadraticPolarization_offDiagonal _ hm]
      change BilinearTensor.tensorOfOutput (m := 2) (n := 2) p i 0 0 = _
      rw [h]
      fin_cases i <;> norm_num [BilinearTensor.W, Matrix.one_apply]
  have hr := (Matrix.rank_submatrix_le (jointQuadratic p.output) id cols).trans
    (jointQuadratic_rank_le p)
  change M.rank ≤ t at hr
  rw [he, Matrix.rank_of_det_ne_zero (by simp), Fintype.card_fin] at hr
  exact hr

theorem projectedW_exact_minimum :
    IsLeast {t | ∃ p : TupleProgram 4 t (Fin 2), BilinearTensor.tensorOfOutput p = BilinearTensor.W} 2 :=
  ⟨⟨projectedW, projectedW_tensor⟩, fun _ ⟨p,h⟩ => projectedW_lower_bound p h⟩

end

end Incidence.ProductWitnessTangent
