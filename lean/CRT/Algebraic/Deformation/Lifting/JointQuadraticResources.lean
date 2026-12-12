module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Lifting.BilinearTensor
public import CRT.Complexity.QuantitativeEscape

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

theorem slotHeight_le_iff [Fintype ι] (p : TupleProgram r t ι) (n : ℕ) :
    slotHeight p ≤ n ↔ ∀ k, ‖slotValue p k‖ ≤ (n : ℝ) := by
  simp [slotHeight, Finset.sup_le_iff, Nat.ceil_le]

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
