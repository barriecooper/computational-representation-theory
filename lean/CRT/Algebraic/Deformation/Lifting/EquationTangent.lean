module

public import CRT.Algebraic.Deformation.Lifting.QuadraticRank
public import CRT.Algebraic.Deformation.Degree

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- The derivative of an equation on a coefficient direction is its linear
coefficient after substituting the affine line through the base point. -/
noncomputable def equationJet {I : Type*} (x v : I → ℂ) (F : MvPolynomial I ℂ) : ℂ :=
  (eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F).coeff 1

def EquationTangent {I : Type*} (S : Set (I → ℂ)) (x v : I → ℂ) : Prop :=
  ∀ F : MvPolynomial I ℂ, (∀ y ∈ S, eval y F = 0) → equationJet x v F = 0

/-- A regular polynomial arc has all its values in the specified locus. -/
def PolynomialArcDirection {I : Type*} (S : Set (I → ℂ)) (x v : I → ℂ) : Prop :=
  ∃ a : I → Polynomial ℂ, (∀ z : ℂ, (fun i => (a i).eval z) ∈ S) ∧
    (∀ i, (a i).coeff 0 = x i) ∧ (∀ i, (a i).coeff 1 = v i)

theorem equationJet_eq_arc {I : Type*} (a : I → Polynomial ℂ) (F : MvPolynomial I ℂ) :
    equationJet (fun i => (a i).coeff 0) (fun i => (a i).coeff 1) F =
      (eval₂ Polynomial.C a F).coeff 1 := by
  let b := fun i => Polynomial.C ((a i).coeff 0) + Polynomial.C ((a i).coeff 1) * Polynomial.X
  have hab : (firstJet ∘ b) = firstJet ∘ a := by
    funext i
    apply TrivSqZeroExt.ext
    · change (b i).coeff 0 = (a i).coeff 0
      simp [b]
    · change (b i).coeff 1 = (a i).coeff 1
      simp [b]
  have h := congrArg TrivSqZeroExt.snd
    (show firstJet (eval₂ Polynomial.C b F) = firstJet (eval₂ Polynomial.C a F) by
      change firstJet (eval₂Hom Polynomial.C b F) = firstJet (eval₂Hom Polynomial.C a F)
      simp only [map_eval₂Hom]
      exact congrArg (fun g => eval₂Hom (firstJet.comp Polynomial.C) g F) hab)
  exact h

theorem PolynomialArcDirection.equationTangent {I : Type*} {S : Set (I → ℂ)}
    {x v : I → ℂ} (h : PolynomialArcDirection S x v) : EquationTangent S x v := by
  obtain ⟨a, ha, hx, hv⟩ := h
  cases (funext hx)
  cases (funext hv)
  intro F hF
  rw [equationJet_eq_arc]
  have hz : eval₂ Polynomial.C a F = 0 := by
    apply Polynomial.funext
    intro z
    change (Polynomial.evalRingHom z) (eval₂Hom Polynomial.C a F) = _
    rw [Polynomial.eval_zero]
    rw [map_eval₂Hom, show (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ by ext x; simp]
    change eval (fun i => (a i).eval z) F = 0
    exact hF _ (ha z)
  rw [hz, Polynomial.coeff_zero]

/-- The Euclidean secant tangent cone is the fibre at zero of the closure
of the nonzero-scale secants. Both scale and direction must converge. -/
def SecantTangentCone {I : Type*} (S : Set (I → ℂ)) (x v : I → ℂ) : Prop :=
  ((0 : ℂ), v) ∈ closure {z : ℂ × (I → ℂ) | z.1 ≠ 0 ∧ x + z.1 • z.2 ∈ S}

/-- Keep the direction coordinates symbolic while expanding in the scale. -/
noncomputable def universalLine {I : Type*} (x : I → ℂ) :
    MvPolynomial I ℂ →+* Polynomial (MvPolynomial I ℂ) :=
  eval₂Hom (Polynomial.C.comp C) (fun i =>
    Polynomial.C (C (x i)) + Polynomial.C (X i) * Polynomial.X)

noncomputable def affineLine {I : Type*} (x v : I → ℂ) :
    MvPolynomial I ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)

theorem universalLine_specialize {I : Type*} (x v : I → ℂ) (F : MvPolynomial I ℂ) :
    (universalLine x F).map (eval v) = affineLine x v F := by
  change (Polynomial.mapRingHom (eval v)) (universalLine x F) = _
  unfold universalLine affineLine
  rw [map_eval₂Hom]
  have h : (Polynomial.mapRingHom (eval v)).comp (Polynomial.C.comp C) = Polynomial.C := by
    ext a
    simp
  rw [h]
  congr 2
  funext i
  simp

theorem affineLine_eval {I : Type*} (x v : I → ℂ) (F : MvPolynomial I ℂ) (z : ℂ) :
    (affineLine x v F).eval z = eval (x + z • v) F := by
  change (Polynomial.evalRingHom z) (affineLine x v F) = _
  unfold affineLine
  rw [map_eval₂Hom, show (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ by ext a; simp]
  change eval _ F = _
  congr 2
  funext i
  change (Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X).eval z =
    x i + z * v i
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- The polynomial divided difference, including its regular value at scale zero. -/
noncomputable def dividedDifference {I : Type*} (x : I → ℂ) (F : MvPolynomial I ℂ)
    (z : ℂ × (I → ℂ)) : ℂ :=
  ((universalLine x F).divX).eval₂ (eval z.2) z.1

theorem dividedDifference_specialize {I : Type*} (x : I → ℂ) (F : MvPolynomial I ℂ)
    (z : ℂ) (v : I → ℂ) :
    dividedDifference x F (z, v) = (affineLine x v F).divX.eval z := by
  unfold dividedDifference
  rw [Polynomial.eval₂_eq_eval_map]
  congr 1
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_divX, Polynomial.coeff_divX,
    ← universalLine_specialize, Polynomial.coeff_map]

theorem dividedDifference_continuous {I : Type*} (x : I → ℂ) (F : MvPolynomial I ℂ) :
    Continuous (dividedDifference x F) := by
  unfold dividedDifference
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, eval_eq]
  fun_prop

theorem secantTangentCone_equationTangent {I : Type*} {S : Set (I → ℂ)}
    {x v : I → ℂ} (h : SecantTangentCone S x v) :
    EquationTangent S x v := by
  intro F hF
  let f := fun z : ℂ × (I → ℂ) => eval (x + z.1 • z.2) F
  have hf : Continuous f := by
    unfold f
    simp only [eval_eq]
    fun_prop
  have hfzero : f (0, v) = 0 := by
    apply closure_minimal _ (isClosed_eq hf continuous_const) h
    rintro ⟨z, w⟩ ⟨_, hw⟩
    exact hF _ hw
  have hx : eval x F = 0 := by simpa [f] using hfzero
  have hc := dividedDifference_continuous x F
  have he : dividedDifference x F (0, v) = 0 := by
    apply closure_minimal _ (isClosed_eq hc continuous_const) h
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    change dividedDifference x F (z, w) = 0
    rw [dividedDifference_specialize]
    have hpoly := congrArg (Polynomial.eval z) (affineLine x w F).X_mul_divX_add
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      affineLine_eval, hF _ hw] at hpoly
    have h0 : (affineLine x w F).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, affineLine_eval]
      simpa using hx
    rw [h0, add_zero] at hpoly
    exact (mul_eq_zero.mp hpoly).resolve_left hz
  rw [dividedDifference_specialize, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_divX] at he
  exact he

theorem equationJet_add_direction {I : Type*} (x v w : I → ℂ) (F : MvPolynomial I ℂ) :
    equationJet x (v + w) F = equationJet x v F + equationJet x w F := by
  change (affineLine x (v + w) F).coeff 1 = _
  change _ = (affineLine x v F).coeff 1 + (affineLine x w F).coeff 1
  have h0 (u : I → ℂ) (G : MvPolynomial I ℂ) :
      (affineLine x u G).coeff 0 = eval x G := by
    rw [Polynomial.coeff_zero_eq_eval_zero, affineLine_eval]
    simp
  induction F using MvPolynomial.induction_on with
  | C a => simp [affineLine]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; abel
  | mul_X p i hp =>
    simp only [map_mul]
    have hX (u : I → ℂ) : affineLine x u (X i) =
        Polynomial.C (x i) + Polynomial.C (u i) * Polynomial.X := by simp [affineLine]
    simp only [hX, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X _ 0, h0, hp, Pi.add_apply]
    ring

theorem equationJet_smul_direction {I : Type*} (x v : I → ℂ) (a : ℂ) (F : MvPolynomial I ℂ) :
    equationJet x (a • v) F = a * equationJet x v F := by
  change (affineLine x (a • v) F).coeff 1 = a * (affineLine x v F).coeff 1
  have h0 (u : I → ℂ) (G : MvPolynomial I ℂ) :
      (affineLine x u G).coeff 0 = eval x G := by
    rw [Polynomial.coeff_zero_eq_eval_zero, affineLine_eval]
    simp
  induction F using MvPolynomial.induction_on with
  | C c => simp [affineLine]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | mul_X p i hp =>
    simp only [map_mul]
    have hX (u : I → ℂ) : affineLine x u (X i) =
        Polynomial.C (x i) + Polynomial.C (u i) * Polynomial.X := by simp [affineLine]
    simp only [hX, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X _ 0, h0, hp, Pi.smul_apply, smul_eq_mul]
    ring

def equationTangentSubmodule {I : Type*} (S : Set (I → ℂ)) (x : I → ℂ) :
    Submodule ℂ (I → ℂ) where
  carrier := {v | EquationTangent S x v}
  zero_mem' F _ := by
    simpa using equationJet_smul_direction x (0 : I → ℂ) 0 F
  add_mem' hv hw F hF := by rw [equationJet_add_direction, hv F hF, hw F hF, add_zero]
  smul_mem' a _ hv F hF := by rw [equationJet_smul_direction, hv F hF, mul_zero]

theorem PolynomialArcDirection.secantTangentCone {I : Type*} {S : Set (I → ℂ)}
    {x v : I → ℂ} (h : PolynomialArcDirection S x v) : SecantTangentCone S x v := by
  obtain ⟨a, ha, hx, hv⟩ := h
  let f (z : ℂ) : ℂ × (I → ℂ) := (z, fun i => (a i).divX.eval z)
  have hf : Continuous f := by
    apply continuous_id.prodMk
    exact continuous_pi fun i => (a i).divX.continuous
  have h0 : f 0 = (0, v) := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i
      change (a i).divX.eval 0 = v i
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
      exact hv i
  have hz : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
  rw [SecantTangentCone, ← h0]
  apply closure_mono (s := f '' ({0}ᶜ : Set ℂ)) _ (hf.continuousWithinAt.mem_closure_image hz)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨hz, ?_⟩
  have he : x + z • (f z).2 = fun i => (a i).eval z := by
    funext i
    have e := congrArg (Polynomial.eval z) ((a i).X_mul_divX_add)
    change x i + z * (a i).divX.eval z = _
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      hx i, add_comm] using e
  rw [he]
  exact ha z

theorem secantTangentCone_zero_of_closed {I : Type*} {S : Set (I → ℂ)}
    (hclosed : IsClosed S) (hscale : ∀ (z : ℂ) {v : I → ℂ}, v ∈ S → z • v ∈ S)
    (v : I → ℂ) : SecantTangentCone S 0 v ↔ v ∈ S := by
  constructor
  · intro hv
    apply closure_minimal (t := Prod.snd ⁻¹' S) _ (hclosed.preimage continuous_snd) hv
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hm := hscale z⁻¹ (by simpa only [zero_add] using hw : z • w ∈ S)
    simpa only [Set.mem_preimage, smul_smul, inv_mul_cancel₀ hz, one_smul] using hm
  · intro hv
    have hf : Continuous (fun z : ℂ => (z, v)) := continuous_id.prodMk continuous_const
    have hz : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
    apply closure_mono (s := (fun z : ℂ => (z, v)) '' ({0}ᶜ : Set ℂ)) _
      (hf.continuousWithinAt.mem_closure_image hz)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz, by simpa only [zero_add] using hscale z hv⟩

/-- At the zero output, the secant cone of the quadratic budget locus
is the locus itself in the same fixed coordinates. -/
theorem quadratic_secantTangentCone_zero (hbox : 2 ≤ 2 ^ ambient)
    (v : DegreeBox r ambient → ℂ) :
    SecantTangentCone (quadraticCoordinates r t ambient) 0 v ↔
      v ∈ quadraticCoordinates r t ambient := by
  apply secantTangentCone_zero_of_closed
  · exact isClosed_of_closure_subset (quadratic_euclideanClosure_eq hbox).le
  · intro z v hv
    obtain ⟨p, hp, rfl⟩ := hv
    let q : TupleProgram r t Unit := ⟨p.program, fun i => z • p.readout i⟩
    have hq : q.output () = z • p.output () := by
      change (z • p.readout ()).eval p.program.registers =
        z • (p.readout ()).eval p.program.registers
      simp [AffineForm.eval, Finset.smul_sum, smul_smul]
    refine ⟨q, ?_, ?_⟩
    · change (q.output ()).totalDegree ≤ 2
      rw [hq, smul_eq_C_mul]
      have h := totalDegree_mul (C z) (p.output ())
      simpa using h.trans (show (C z : Polynomials r).totalDegree + (p.output ()).totalDegree ≤ 2 by
        simpa using hp)
    · funext e
      change (q.output ()).coeff (boxExponent e) = z * (p.output ()).coeff (boxExponent e)
      rw [hq, smul_eq_C_mul, coeff_C_mul]

theorem equationTangent_coordinate_zero {I : Type*} {S : Set (I → ℂ)}
    {x v : I → ℂ} (h : EquationTangent S x v) (i : I)
    (hi : ∀ y ∈ S, y i = 0) : v i = 0 := by
  have he := h (X i) (fun y hy => by rw [eval_X]; exact hi y hy)
  simpa [equationJet] using he

private theorem monomial_attainable_one (d : Fin r →₀ ℕ) (hd : d.degree ≤ 2) :
    ∃ p : TupleProgram r 1 Unit, p.output () = monomial d 1 := by
  have hdeg : (monomial d (1 : ℂ)).totalDegree ≤ 2 := (totalDegree_monomial_le _ _).trans hd
  by_cases h : d.degree = 2
  · obtain ⟨e, he, hedeg⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
    obtain ⟨f, rfl⟩ := le_iff_exists_add.mp he
    have hf : f.degree = 1 := by rw [map_add, hedeg] at h; omega
    obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff e).mp hedeg
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff f).mp hf
    apply quadratic_output_of_factors hdeg (fun _ => X i) (fun _ => X j)
      (fun _ => isHomogeneous_X ℂ i) (fun _ => isHomogeneous_X ℂ j)
    rw [homogeneousComponent_eq_self (isHomogeneous_monomial _ h), Fin.sum_univ_one,
      X, X, monomial_mul_monomial, mul_one]
  · apply quadratic_output_of_factors hdeg (fun _ => 0) (fun _ => 0)
      (fun _ => isHomogeneous_zero _ _ _) (fun _ => isHomogeneous_zero _ _ _)
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial (1 : ℂ) rfl)]
    simp [Ne.symm h]

private theorem quadratic_coordinate_axis {e : DegreeBox r ambient}
    (he : (boxExponent e).degree ≤ 2) :
    Pi.single e (1 : ℂ) ∈ quadraticCoordinates r 1 ambient := by
  classical
  obtain ⟨p, hp⟩ := monomial_attainable_one _ he
  refine ⟨p, ?_, ?_⟩
  · change (p.output ()).totalDegree ≤ 2
    exact hp ▸ (totalDegree_monomial_le _ _).trans he
  · funext f
    change (p.output ()).coeff (boxExponent f) = _
    rw [hp, coeff_monomial]
    simp [Pi.single_apply, (boxExponent_injective r ambient).eq_iff, eq_comm]

theorem zero_in_quadraticCoordinates (r t ambient : ℕ) :
    (0 : DegreeBox r ambient → ℂ) ∈ quadraticCoordinates r t ambient := by
  obtain ⟨p, hp⟩ := (quadratic_exact_iff_rank (f := (0 : Polynomials r))
    (by simp : (0 : Polynomials r).totalDegree ≤ 2)).mpr (by simp [quadraticPolarization])
  refine ⟨p, ?_, ?_⟩
  · change (p.output ()).totalDegree ≤ 2
    simp [hp]
  · funext e
    change (p.output ()).coeff (boxExponent e) = 0
    simp [hp]

/-- At positive budget the coordinate axes of total degree at most two span
the entire equation tangent at zero. Higher-degree coordinates are excluded
by their own linear equations. -/
theorem quadratic_equationTangent_zero_iff (hbox : 2 ≤ 2 ^ ambient) (ht : 1 ≤ t)
    (v : DegreeBox r ambient → ℂ) :
    EquationTangent (quadraticCoordinates r t ambient) 0 v ↔
      ∀ e, 2 < (boxExponent e).degree → v e = 0 := by
  classical
  constructor
  · intro hv e he
    apply equationTangent_coordinate_zero hv e
    rintro _ ⟨p, hp, rfl⟩
    exact scalarCoordinatesIn_vanish_high p hp e he
  · intro hv
    let S := quadraticCoordinates r t ambient
    let M := equationTangentSubmodule S 0
    change v ∈ M
    have axis (e : DegreeBox r ambient) (he : (boxExponent e).degree ≤ 2) :
        Pi.single e (1 : ℂ) ∈ M :=
      secantTangentCone_equationTangent
        ((quadratic_secantTangentCone_zero hbox _).mpr
          ((quadraticCoordinates_mono r ambient ht) (quadratic_coordinate_axis he)))
    have hs : v = ∑ e ∈ Finset.univ.filter (fun e => (boxExponent e).degree ≤ 2),
        v e • Pi.single e (1 : ℂ) := by
      funext f
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero]
      by_cases h : (boxExponent f).degree ≤ 2
      · simp [h]
      · rw [hv f (Nat.lt_of_not_ge h)]
        simp [h]
    rw [hs]
    exact M.sum_mem fun e he => M.smul_mem _ (axis e (Finset.mem_filter.mp he).2)

theorem quadratic_secant_strict (hbox : 2 ≤ 2 ^ ambient) (ht : 1 ≤ t) (hr : 2 * t < r) :
    {v : DegreeBox r ambient → ℂ | SecantTangentCone (quadraticCoordinates r t ambient) 0 v} ⊂
      {v : DegreeBox r ambient → ℂ | EquationTangent (quadraticCoordinates r t ambient) 0 v} := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ hv => secantTangentCone_equationTangent hv, ?_⟩
  let f := diagonalQuadratic r
  let v : DegreeBox r ambient → ℂ := coefficientsInBox f
  have hf : f.totalDegree ≤ 2 := (diagonalQuadratic_homogeneous r).totalDegree_le
  have htan : EquationTangent (quadraticCoordinates r t ambient) 0 v :=
    (quadratic_equationTangent_zero_iff hbox ht v).mpr (fun e he =>
      coeff_eq_zero_of_totalDegree_lt (hf.trans_lt he))
  intro he
  have hmem : v ∈ {v | EquationTangent (quadraticCoordinates r t ambient) 0 v} := htan
  rw [← he] at hmem
  have hcone : SecantTangentCone (quadraticCoordinates r t ambient) 0 v := hmem
  obtain ⟨p, hp, hcoord⟩ := (quadratic_secantTangentCone_zero hbox v).mp hcone
  have hcp : coefficientsInBox (ambient := ambient) (p.output ()) = coefficientsInBox f := hcoord
  have hout : p.output () = f := by
    simpa only [polynomialFromBox_coefficientsInBox ((show (p.output ()).totalDegree ≤ 2 from hp).trans hbox),
      polynomialFromBox_coefficientsInBox (hf.trans hbox)] using congrArg polynomialFromBox hcp
  have h := quadraticPolarization_rank_le p ()
  rw [hout, diagonalQuadratic_rank] at h
  omega

/-- Extract one input coefficient from each coefficient of a parameter polynomial. -/
noncomputable def coordinateArc (g : Polynomial (Polynomials r)) (m : Fin r →₀ ℕ) :
    Polynomial ℂ :=
  ∑ n ∈ g.support, Polynomial.monomial n ((g.coeff n).coeff m)

theorem coordinateArc_coeff (g : Polynomial (Polynomials r)) (m : Fin r →₀ ℕ) (n : ℕ) :
    (coordinateArc g m).coeff n = (g.coeff n).coeff m := by
  classical
  unfold coordinateArc
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_monomial, Ne.symm hj]
  · intro hn
    simp [Polynomial.notMem_support_iff.mp hn]

theorem coordinateArc_eval (g : Polynomial (Polynomials r)) (m : Fin r →₀ ℕ) (z : ℂ) :
    (coordinateArc g m).eval z = (g.eval (C z)).coeff m := by
  change Polynomial.evalRingHom z (coordinateArc g m) = _
  unfold coordinateArc
  rw [map_sum]
  change (∑ i ∈ g.support, (Polynomial.monomial i ((g.coeff i).coeff m)).eval z) = _
  simp only [Polynomial.eval_monomial]
  rw [Polynomial.eval_eq_sum, Polynomial.sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_pow, mul_comm (g.coeff i), coeff_C_mul, mul_comm]

noncomputable def markedCoordinates (ambient : ℕ) (p : TupleProgram r t ι)
    (d : Direction r t ι) : ι × DegreeBox r ambient → ℂ :=
  fun (i, e) => (J p d i).coeff (boxExponent e)

noncomputable def fixedBudgetCoordinates (r t ambient : ℕ) (ι : Type) :
    Set (ι × DegreeBox r ambient → ℂ) :=
  Set.range fun p : TupleProgram r t ι => fun (i, e) => (p.output i).coeff (boxExponent e)

theorem family_polynomialArc (p : TupleProgram r t ι) (f : PolynomialFamily r t ι)
    (hf : f.BasedAt p) :
    PolynomialArcDirection (fixedBudgetCoordinates r t ambient ι)
      (fun (i, e) => (p.output i).coeff (boxExponent e)) (markedCoordinates ambient p f.direction) := by
  refine ⟨fun (i, e) => coordinateArc (f.output i) (boxExponent e), ?_, ?_, ?_⟩
  · intro z
    refine ⟨f.specialize z, ?_⟩
    funext k
    obtain ⟨i, e⟩ := k
    dsimp only
    rw [f.specialize_output, coordinateArc_eval]
  · rintro ⟨i, e⟩
    rw [coordinateArc_coeff]
    have h := congrArg TrivSqZeroExt.fst (f.output_jet hf i)
    exact congrArg (fun q : Polynomials r => q.coeff (boxExponent e)) (h.trans (dualOutput_fst p _ i))
  · rintro ⟨i, e⟩
    rw [coordinateArc_coeff, PolynomialFamily.output_coeff_one hf]
    rfl

theorem marked_polynomialArc (p : TupleProgram r t ι) (d : Direction r t ι) :
    PolynomialArcDirection (fixedBudgetCoordinates r t ambient ι)
      (fun (i, e) => (p.output i).coeff (boxExponent e)) (markedCoordinates ambient p d) := by
  simpa only [affinePath_direction] using family_polynomialArc p (affinePath p d) (affinePath_based p d)

theorem marked_equationTangent (p : TupleProgram r t ι) (d : Direction r t ι) :
    EquationTangent (fixedBudgetCoordinates r t ambient ι)
      (fun (i, e) => (p.output i).coeff (boxExponent e)) (markedCoordinates ambient p d) :=
  (marked_polynomialArc p d).equationTangent

/-- The coefficient direction of the actual bilinear polynomial, in a
fixed box. It is realized by an output arc through the zero output. -/
noncomputable def xyCoordinates : Unit × DegreeBox 2 ambient → ℂ :=
  fun (_, e) => (X 0 * X 1 : Polynomials 2).coeff (boxExponent e)

theorem xy_polynomialArc_at_zero :
    PolynomialArcDirection (fixedBudgetCoordinates 2 1 ambient Unit)
      (fun (i, e) => (zeroZero.output i).coeff (boxExponent e)) xyCoordinates := by
  obtain ⟨f, hf, ho⟩ := polynomial_unramified_lift
  have ha := family_polynomialArc (ambient := ambient) xZero f hf
  have hd : markedCoordinates ambient xZero f.direction = xyCoordinates := by
    funext q
    obtain ⟨i, e⟩ := q
    cases i
    change (J xZero f.direction ()).coeff (boxExponent e) = _
    rw [← f.output_coeff_one hf, ho, Polynomial.coeff_C_mul_X]
    rfl
  rw [hd, zero_examples_same_output.2, ← zero_examples_same_output.1] at ha
  exact ha

theorem xy_not_marked_at_zero (hbox : 2 ≤ 2 ^ ambient) :
    xyCoordinates (ambient := ambient) ∉ Set.range (markedCoordinates ambient zeroZero) := by
  rintro ⟨d, hd⟩
  have he : coefficientsInBox (ambient := ambient) (J zeroZero d ()) =
      coefficientsInBox (ambient := ambient) (X 0 * X 1 : Polynomials 2) := by
    funext e
    exact congrFun hd ((), e)
  have hJ := (J_degree_le zeroZero d ()).trans hbox
  have hxy : (X 0 * X 1 : Polynomials 2).totalDegree ≤ 2 ^ ambient := by
    apply le_trans (totalDegree_mul _ _)
    simpa using hbox
  have hp : J zeroZero d () = (X 0 * X 1 : Polynomials 2) := by
    simpa only [polynomialFromBox_coefficientsInBox hJ,
      polynomialFromBox_coefficientsInBox hxy] using congrArg polynomialFromBox he
  apply xy_obstructed_at_zeroZero
  apply (obstruction_zero_iff _ _).mpr
  refine ⟨d, fun i => ?_⟩
  cases i
  rw [← J_eq_dual]
  exact hp

theorem zero_marked_tangent_strict (hbox : 2 ≤ 2 ^ ambient) :
    Set.range (markedCoordinates ambient zeroZero) ⊂
      {v | EquationTangent (fixedBudgetCoordinates 2 1 ambient Unit)
        (fun (i, e) => (zeroZero.output i).coeff (boxExponent e)) v} := by
  apply Set.ssubset_iff_subset_ne.mpr
  constructor
  · intro v hv
    obtain ⟨d, hd⟩ := hv
    rw [← hd]
    exact marked_equationTangent zeroZero d
  · intro h
    have hv := (xy_polynomialArc_at_zero (ambient := ambient)).equationTangent
    exact xy_not_marked_at_zero hbox (h.symm ▸ hv)

end Incidence.ProductWitnessTangent
