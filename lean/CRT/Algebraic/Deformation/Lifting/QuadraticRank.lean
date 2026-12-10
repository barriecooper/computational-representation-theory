module

public import CRT.Algebraic.Deformation.Lifting.CoefficientGeometry
public import CRT.Algebraic.Deformation.AffineTransport
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Topology

/-- A degree-bounded coefficient vector determines evaluation by a finite
linear combination, even for points in the closure of the witness image. -/
noncomputable def boxEval {r t : Nat} (z : Fin r → ℂ) (c : DegreeBox r t → ℂ) : ℂ :=
  ∑ e, c e * ∏ j, z j ^ (e j).val

theorem boxEval_continuous {r t : Nat} (z : Fin r → ℂ) :
    Continuous (boxEval (t := t) z) := by
  unfold boxEval
  fun_prop

theorem boxExponent_injective (r t : Nat) : Function.Injective (@boxExponent r t) := by
  intro a b h
  have he := Finsupp.equivFunOnFinite.symm.injective h
  funext i
  exact Fin.ext (congrFun he i)

theorem boxEval_polynomial {f : Polynomials r} (degree : f.totalDegree ≤ 2 ^ t) (z : Fin r → ℂ) :
    boxEval (t := t) z (fun e => f.coeff (boxExponent e)) = eval z f := by
  classical
  rw [eval_eq']
  let E := Finset.univ.image (@boxExponent r t)
  have hs : f.support ⊆ E := by
    intro m hm
    obtain ⟨e, rfl⟩ := supported_in_box degree (mem_support_iff.mp hm)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  rw [Finset.sum_subset hs (fun m _ hm => by simp [notMem_support_iff.mp hm])]
  unfold boxEval
  change _ = ∑ m ∈ E, f.coeff m * ∏ j, z j ^ m j
  rw [Finset.sum_image (fun _ _ _ _ h => boxExponent_injective r t h)]
  rfl

theorem boxEval_output (p : TupleProgram r t ι) (i : ι) (z : Fin r → ℂ) :
    boxEval z (fun e => coordinates p (i, e)) = eval z (p.output i) :=
  boxEval_polynomial (output_degree_bound p i) z

private theorem eval_form (f : AffineForm r t) (v : Fin t → Polynomials r) (x : Fin r → ℂ) :
    eval x (f.eval v) =
      f (constantSlot r t) + (∑ j, f (inputSlot t j) * x j) +
        ∑ j, f (registerSlot j) * eval x (v j) := by
  rw [← evaluateForm_baseline, evaluateForm_map]
  simp only [Function.comp_def, eval_X, eval_C]
  exact evaluateForm_slots x f (fun j => eval x (v j))

/-- Polarization by second differences at basis vectors. For degree at
most two this is the symmetric matrix of the quadratic part, scaled so
that diagonal entries are twice the square coefficients. -/
def polarMatrix {r : Nat} {K : Type*} [AddGroup K] (f : (Fin r → ℂ) → K) : Matrix (Fin r) (Fin r) K :=
  fun i j => f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) -
    f (Pi.single j 1) + f 0

theorem polarMatrix_one_product (p : TupleProgram r 1 Unit) :
    ∃ (L H : Fin r → ℂ) (c : ℂ), polarMatrix (fun z => eval z (p.output ())) =
      Matrix.of (fun i j => c * (L i * H j + H i * L j)) := by
  obtain ⟨p, g⟩ := p
  cases p with
  | push prev l h =>
    cases prev
    let L (i : Fin r) := l (inputSlot 0 i)
    let H (i : Fin r) := h (inputSlot 0 i)
    let G (i : Fin r) := g () (inputSlot 1 i)
    let c := g () (registerSlot 0)
    have he (z : Fin r → ℂ) :
        eval z ((⟨Program.push Program.empty l h, g⟩ : TupleProgram r 1 Unit).output ()) =
          g () (constantSlot r 1) + (∑ i, G i * z i) +
            c * ((l (constantSlot r 0) + ∑ i, L i * z i) *
              (h (constantSlot r 0) + ∑ i, H i * z i)) := by
      unfold TupleProgram.output Program.output
      rw [eval_form]
      simp only [Fin.sum_univ_one, Program.registers, Fin.cons_zero, map_mul, eval_form,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, c, G, L, H]
    refine ⟨L, H, c, ?_⟩
    ext i j
    simp only [polarMatrix, he, Pi.add_apply, Pi.zero_apply, mul_add, mul_zero,
        Finset.sum_add_distrib, Finset.sum_const_zero, Finset.mul_sum, Matrix.of_apply]
    simp [Pi.single_apply, mul_ite]
    ring
theorem polarMatrix_det_one_product (p : TupleProgram 3 1 Unit) :
    (polarMatrix (fun z => eval z (p.output ()))).det = 0 := by
  obtain ⟨L, H, c, h⟩ := polarMatrix_one_product p
  rw [h, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

/-- Degree-two multiplication, with no degree bound on either operand. -/
theorem homogeneousComponent_two_mul (a b : Polynomials r) :
    homogeneousComponent 2 (a * b) =
      homogeneousComponent 0 a * homogeneousComponent 2 b +
      homogeneousComponent 1 a * homogeneousComponent 1 b +
      homogeneousComponent 2 a * homogeneousComponent 0 b := by
  induction a using MvPolynomial.induction_on' with
  | add a a' ha ha' =>
    simp only [add_mul, map_add, ha, ha']
    ring
  | monomial d c =>
    induction b using MvPolynomial.induction_on' with
    | add b b' hb hb' =>
      simp only [mul_add, map_add, hb, hb']
      ring
    | monomial e k =>
      rw [monomial_mul_monomial]
      simp only [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial k rfl),
        homogeneousComponent_of_mem (isHomogeneous_monomial (c * k) rfl),
        map_add Finsupp.degree]
      split_ifs <;> first | omega | simp [monomial_mul_monomial]

/-- One quadratic generator per actual product, in the register order. -/
noncomputable def quadraticGenerators : Program r t → Fin t → Polynomials r
  | .empty => Fin.elim0
  | .push p a b => Fin.cons
      (homogeneousComponent 1 (p.output a) * homogeneousComponent 1 (p.output b))
      (quadraticGenerators p)

theorem quadraticGenerators_factor (p : Program r t) (j : Fin t) :
    ∃ a b : Polynomials r, a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧
      quadraticGenerators p j = a * b := by
  induction p with
  | empty => exact j.elim0
  | push p a b ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨_, _, homogeneousComponent_isHomogeneous 1 _, homogeneousComponent_isHomogeneous 1 _,
        rfl⟩
    · simpa [quadraticGenerators] using ih k

private theorem quadratic_output_of_registers (p : Program r t)
    (S : Submodule ℂ (Polynomials r))
    (h : ∀ j, homogeneousComponent 2 (p.registers j) ∈ S) (f : AffineForm r t) :
    homogeneousComponent 2 (p.output f) ∈ S := by
  unfold Program.output AffineForm.eval
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply S.smul_mem
  refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) j
  · simp [basis, homogeneousComponent_of_mem (isHomogeneous_one (Fin r) ℂ)]
  · simp [basis, homogeneousComponent_of_mem (isHomogeneous_X ℂ k)]
  · simpa [basis] using h k

/-- High-degree intermediate terms are discarded by the homogeneous projection.
Every quadratic register part and every affine readout lies in the span of the
actual products of the operand linear parts. -/
theorem quadratic_register_mem (p : Program r t) (j : Fin t) :
    homogeneousComponent 2 (p.registers j) ∈
      Submodule.span ℂ (Set.range (quadraticGenerators p)) := by
  induction p with
  | empty => exact j.elim0
  | push p a b ih =>
    let S := Submodule.span ℂ (Set.range (quadraticGenerators (p.push a b)))
    have hs : ∀ k, homogeneousComponent 2 (p.registers k) ∈ S := by
      intro k
      apply Submodule.span_mono (s := Set.range (quadraticGenerators p)) _ (ih k)
      rintro _ ⟨l, rfl⟩
      exact ⟨l.succ, rfl⟩
    refine Fin.cases ?_ hs j
    change homogeneousComponent 2 (p.output a * p.output b) ∈ S
    rw [homogeneousComponent_two_mul, homogeneousComponent_zero, homogeneousComponent_zero,
      mul_comm (homogeneousComponent 2 (p.output a))]
    apply S.add_mem (S.add_mem ?_ ?_) ?_
    · rw [← smul_eq_C_mul]
      exact S.smul_mem _ (quadratic_output_of_registers p S hs b)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · rw [← smul_eq_C_mul]
      exact S.smul_mem _ (quadratic_output_of_registers p S hs a)

theorem quadratic_output_sum (p : TupleProgram r t ι) (i : ι) :
    ∃ c : Fin t → ℂ, homogeneousComponent 2 (p.output i) =
      ∑ j, c j • quadraticGenerators p.program j := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (quadratic_output_of_registers p.program _ (quadratic_register_mem p.program) (p.readout i))
  exact ⟨c, hc.symm⟩

private theorem eval_first_add (a : Polynomials r) (x y : Fin r → ℂ) :
    eval (x + y) (homogeneousComponent 1 a) =
      eval x (homogeneousComponent 1 a) + eval y (homogeneousComponent 1 a) := by
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | monomial d c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hd.symm
      rw [← C_mul_X_eq_monomial]
      simp [mul_add]
    · simp

private theorem eval_linear_add {a : Polynomials r} (ha : a.IsHomogeneous 1) (x y : Fin r → ℂ) :
    eval (x + y) a = eval x a + eval y a := by
  simpa only [homogeneousComponent_eq_self ha] using eval_first_add a x y

private theorem eval_linear_zero {a : Polynomials r} (ha : a.IsHomogeneous 1) :
    eval 0 a = 0 := by
  have h := eval_linear_add ha 0 0
  rw [add_zero, left_eq_add] at h
  exact h

private theorem first_mem_empty_span (f : Polynomials r) :
    homogeneousComponent 1 f ∈ (Program.empty : Program r 0).span := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | monomial d c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp hd.symm
      rw [← C_mul_X_eq_monomial, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Program.input_mem .empty j)
    · exact Submodule.zero_mem _

theorem degree_two_split {f : Polynomials r} (hf : f.totalDegree ≤ 2) :
    f = (homogeneousComponent 0 f + homogeneousComponent 1 f) + homogeneousComponent 2 f := by
  have he : (∑ n ∈ Finset.range 3, homogeneousComponent n f) = f := by
    calc
      _ = ∑ n ∈ Finset.range (f.totalDegree + 1), homogeneousComponent n f := by
        symm
        apply Finset.sum_subset (Finset.range_mono (show f.totalDegree + 1 ≤ 3 by omega))
        intro n _ hn
        exact homogeneousComponent_eq_zero n f (by simpa using hn)
      _ = f := sum_homogeneousComponent f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at he
  exact he.symm

/-- A supplied factorization of the quadratic component can be scheduled with
one product per supplied factor pair. -/
theorem quadratic_output_of_factors {f : Polynomials r} (hf : f.totalDegree ≤ 2)
    (a b : Fin t → Polynomials r) (ha : ∀ j, (a j).IsHomogeneous 1)
    (hb : ∀ j, (b j).IsHomogeneous 1)
    (he : homogeneousComponent 2 f = ∑ j, a j * b j) :
    ∃ p : TupleProgram r t Unit, p.output () = f := by
  classical
  have mem (g : Polynomials r) (hg : g.IsHomogeneous 1) :
      g ∈ (Program.empty : Program r 0).span := by
    simpa only [homogeneousComponent_eq_self hg] using first_mem_empty_span g
  obtain ⟨q, hq, hprod⟩ := (Program.empty : Program r 0).schedule (Finset.univ : Finset (Fin t))
    (fun j => a j * b j) fun j _ => ⟨a j, mem _ (ha j), b j, mem _ (hb j), rfl⟩
  have hzero : homogeneousComponent 0 f ∈ (Program.empty : Program r 0).span := by
    rw [homogeneousComponent_zero, ← mul_one (C (f.coeff 0)), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Program.one_mem .empty)
  have hmem : f ∈ q.span := by
    rw [degree_two_split hf, he]
    exact q.span.add_mem
      (hq (Submodule.add_mem _ hzero (first_mem_empty_span f)))
      (q.span.sum_mem fun j hj => hprod j hj)
  obtain ⟨g, hg⟩ := (q.mem_span_iff f).mp hmem
  have out : ∃ p : TupleProgram r (0 + (Finset.univ : Finset (Fin t)).card) Unit,
      p.output () = f := ⟨⟨q, fun _ => g⟩, hg⟩
  have count : 0 + (Finset.univ : Finset (Fin t)).card = t := by simp
  exact (congrArg (fun k => ∃ p : TupleProgram r k Unit, p.output () = f) count).mp out

/-- Exact attainability in degree at most two is equivalent to a factorization
of the homogeneous quadratic part with the stated number of factor pairs. -/
theorem quadratic_output_iff_factors {f : Polynomials r} (hf : f.totalDegree ≤ 2) :
    (∃ p : TupleProgram r t Unit, p.output () = f) ↔
      ∃ a b : Fin t → Polynomials r, (∀ j, (a j).IsHomogeneous 1) ∧
        (∀ j, (b j).IsHomogeneous 1) ∧ homogeneousComponent 2 f = ∑ j, a j * b j := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨c, hc⟩ := quadratic_output_sum p ()
    choose a b ha hb hab using quadraticGenerators_factor p.program
    refine ⟨(fun j => c j • a j), b, (fun j => by simpa only [smul_eq_C_mul] using (ha j).C_mul (c j)), hb, ?_⟩
    simpa only [hab, smul_mul_assoc] using hc
  · rintro ⟨a, b, ha, hb, he⟩
    exact quadratic_output_of_factors hf a b ha hb he

def polarization : Polynomials r →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun f := polarMatrix fun z => eval z f
  map_add' f g := by
    ext i j
    simp only [polarMatrix, map_add, Matrix.add_apply]
    abel
  map_smul' c f := by
    ext i j
    simp only [polarMatrix, smul_eq_C_mul, map_mul, eval_C, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- The polarization of the homogeneous quadratic component, even when the
full polynomial contains terms of higher degree. -/
noncomputable def quadraticPolarization (f : Polynomials r) : Matrix (Fin r) (Fin r) ℂ :=
  polarization (homogeneousComponent 2 f)

theorem quadraticPolarization_rank_le (p : TupleProgram r t ι) (i : ι) :
    (quadraticPolarization (p.output i)).rank ≤ 2 * t := by
  classical
  obtain ⟨c, hc⟩ := quadratic_output_sum p i
  choose a b ha hb hab using quadraticGenerators_factor p.program
  let A : Matrix (Fin r) (Fin t ⊕ Fin t) ℂ := fun u =>
    Sum.elim (fun j => eval (Pi.single u 1) (a j)) (fun j => eval (Pi.single u 1) (b j))
  let B : Matrix (Fin t ⊕ Fin t) (Fin r) ℂ := fun j v =>
    Sum.elim (fun k => c k * eval (Pi.single v 1) (b k))
      (fun k => c k * eval (Pi.single v 1) (a k)) j
  have hm : quadraticPolarization (p.output i) = A * B := by
    unfold quadraticPolarization
    rw [hc, map_sum]
    simp_rw [hab, map_smul]
    apply Matrix.ext
    intro u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.sum_apply, Matrix.smul_apply, A, B, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change c j * polarMatrix (fun z => eval z (a j * b j)) u v = _
    unfold polarMatrix
    simp only [map_mul, eval_linear_add (ha j), eval_linear_add (hb j),
      eval_linear_zero (ha j), eval_linear_zero (hb j)]
    ring
  rw [hm]
  calc
    (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin t ⊕ Fin t) := Matrix.rank_le_card_width A
    _ = 2 * t := by simp [two_mul]

/-- The diagonal sum of squares provides a family attaining the rank bound. -/
noncomputable def diagonalQuadratic (r : ℕ) : Polynomials r :=
  ∑ j : Fin r, X j ^ 2

theorem diagonalQuadratic_homogeneous (r : ℕ) : (diagonalQuadratic r).IsHomogeneous 2 := by
  exact IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_X ℂ j).pow 2

theorem diagonalQuadratic_rank (r : ℕ) :
    (quadraticPolarization (diagonalQuadratic r)).rank = r := by
  classical
  have hm : quadraticPolarization (diagonalQuadratic r) =
      Matrix.diagonal (fun _ : Fin r => (2 : ℂ)) := by
    rw [quadraticPolarization, homogeneousComponent_eq_self (diagonalQuadratic_homogeneous r),
      diagonalQuadratic, map_sum]
    apply Matrix.ext
    intro u v
    rw [Matrix.sum_apply]
    have entry (j : Fin r) :
        polarization (X j ^ 2 : Polynomials r) u v =
          if j = u ∧ j = v then 2 else 0 := by
      change polarMatrix (fun z => eval z (X j ^ 2)) u v = _
      by_cases hu : u = j
      · subst u
        by_cases hv : v = j
        · subst v
          norm_num [polarMatrix, Pi.single_apply, Pi.add_apply]
        · simp [polarMatrix, Pi.add_apply, Ne.symm hv]
      · by_cases hv : v = j
        · subst v
          simp [polarMatrix, Pi.add_apply, Ne.symm hu]
        · simp [polarMatrix, Pi.add_apply, Ne.symm hu, Ne.symm hv]
    simp_rw [entry]
    by_cases h : u = v
    · subst v
      simp
    · rw [Matrix.diagonal_apply_ne _ h]
      exact Finset.sum_eq_zero fun j _ => by simp [show ¬ (j = u ∧ j = v) from fun hj => h (hj.1.symm.trans hj.2)]
  rw [hm, Matrix.rank_diagonal]
  simp

/-- For a diagonal sum of squares on twice as many inputs, the stated number
of products is both attainable and optimal in the unrestricted sequential model. -/
theorem diagonalQuadratic_even_optimal (t : ℕ) :
    (∃ p : TupleProgram (t + t) t Unit, p.output () = diagonalQuadratic (t + t)) ∧
    ∀ {s}, (∃ p : TupleProgram (t + t) s Unit, p.output () = diagonalQuadratic (t + t)) → t ≤ s := by
  constructor
  · let u (j : Fin t) : Polynomials (t + t) := X (Fin.castAdd t j)
    let v (j : Fin t) : Polynomials (t + t) := X (Fin.natAdd t j)
    apply quadratic_output_of_factors (diagonalQuadratic_homogeneous _).totalDegree_le
      (fun j => u j + C Complex.I * v j) (fun j => u j - C Complex.I * v j)
    · intro j
      exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)
    · intro j
      exact (isHomogeneous_X ℂ _).sub ((isHomogeneous_X ℂ _).C_mul _)
    · rw [homogeneousComponent_eq_self (diagonalQuadratic_homogeneous _), diagonalQuadratic,
        Fin.sum_univ_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change u j ^ 2 + v j ^ 2 = (u j + C Complex.I * v j) * (u j - C Complex.I * v j)
      have hi : (C Complex.I : Polynomials (t + t)) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      linear_combination v j ^ 2 * hi
  · rintro s ⟨p, hp⟩
    have h := quadraticPolarization_rank_le p ()
    rw [hp, diagonalQuadratic_rank] at h
    omega

/-- Read an actual output in a chosen ambient box independently of its budget. -/
noncomputable def scalarCoordinatesIn (ambient : ℕ) (p : TupleProgram r t Unit) :
    DegreeBox r ambient → ℂ :=
  fun e => (p.output ()).coeff (boxExponent e)

theorem scalarCoordinatesIn_vanish_high (p : TupleProgram r t Unit)
    (h : (p.output ()).totalDegree ≤ 2) (e : DegreeBox r ambient)
    (he : 2 < (boxExponent e).degree) :
    scalarCoordinatesIn ambient p e = 0 :=
  coeff_eq_zero_of_totalDegree_lt (h.trans_lt he)

theorem scalarCoordinatesIn_closure_vanish_high
    (c : DegreeBox r ambient → ℂ)
    (hc : c ∈ closure ((fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p) ''
      {p | (p.output ()).totalDegree ≤ 2}))
    (e : DegreeBox r ambient) (he : 2 < (boxExponent e).degree) : c e = 0 := by
  apply closure_minimal _ (isClosed_eq (continuous_apply e) continuous_const) hc
  rintro _ ⟨p, hp, rfl⟩
  exact scalarCoordinatesIn_vanish_high p hp e he

noncomputable def quadraticBoxEval (z : Fin r → ℂ) :
    MvPolynomial (DegreeBox r ambient) ℂ :=
  ∑ e, (if (boxExponent e).degree = 2 then X e else 0) * C (∏ j, z j ^ (e j).val)

/-- A polynomial minor in a fixed ambient box. Its entries use only the
total degree two coefficients, even if the box stores higher degrees. -/
noncomputable def quadraticMinorPolynomial (rows cols : Fin (2 * t + 1) → Fin r) :
    MvPolynomial (DegreeBox r ambient) ℂ :=
  ((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).det

theorem eval_quadraticMinorPolynomial (hbox : 2 ≤ 2 ^ ambient)
    (p : TupleProgram r t Unit) (rows cols : Fin (2 * t + 1) → Fin r) :
    eval (scalarCoordinatesIn ambient p) (quadraticMinorPolynomial rows cols) = 0 := by
  have he (z : Fin r → ℂ) :
      eval (scalarCoordinatesIn ambient p) (quadraticBoxEval z) =
        eval z (homogeneousComponent 2 (p.output ())) := by
    rw [← boxEval_polynomial (t := ambient)
      ((homogeneousComponent_isHomogeneous 2 (p.output ())).totalDegree_le.trans hbox) z]
    unfold quadraticBoxEval boxEval
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : (boxExponent e).degree = 2 <;>
      simp [h, scalarCoordinatesIn, coeff_homogeneousComponent]
  have hm : (quadraticPolarization (p.output ())).submatrix rows cols =
      (((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).map
        (eval (scalarCoordinatesIn ambient p))) := by
    apply Matrix.ext
    intro u v
    change polarMatrix (fun z => eval z (homogeneousComponent 2 (p.output ()))) (rows u) (cols v) =
      eval (scalarCoordinatesIn ambient p) (polarMatrix (@quadraticBoxEval r ambient) (rows u) (cols v))
    simp only [polarMatrix, map_sub, map_add, he]
  rw [quadraticMinorPolynomial, RingHom.map_det]
  change (((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).map
    (eval (scalarCoordinatesIn ambient p))).det = 0
  rw [← hm]
  by_contra hn
  have h := (Matrix.rank_submatrix_le (quadraticPolarization (p.output ())) rows cols).trans
    (quadraticPolarization_rank_le p ())
  rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at h
  omega

theorem quadraticMinor_vanishes_on_closure (hbox : 2 ≤ 2 ^ ambient)
    (rows cols : Fin (2 * t + 1) → Fin r) (x : DegreeBox r ambient → ℂ)
    (hx : x ∈ closure (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p))) :
    eval x (quadraticMinorPolynomial rows cols) = 0 := by
  let f : (DegreeBox r ambient → ℂ) → ℂ := fun c => eval c (quadraticMinorPolynomial rows cols)
  have hf : Continuous f := by
    unfold f
    simp only [eval_eq]
    fun_prop
  apply closure_minimal _ (isClosed_eq hf continuous_const) hx
  rintro _ ⟨p, rfl⟩
  exact eval_quadraticMinorPolynomial hbox p rows cols

/-- The same obstruction is an explicit polynomial in the finite
coefficient coordinates, so it also applies to their Zariski closure. -/
noncomputable def polarDetPolynomial : MvPolynomial (Unit × DegreeBox 3 1) ℂ :=
  (polarMatrix (fun z => ∑ e : DegreeBox 3 1,
    X ((), e) * C (∏ j, z j ^ (e j).val))).det

theorem eval_polarDetPolynomial (c : Unit × DegreeBox 3 1 → ℂ) :
    eval c polarDetPolynomial = (polarMatrix (fun z => boxEval z (fun e => c ((), e)))).det := by
  unfold polarDetPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [polarMatrix, boxEval, map_sum, Matrix.map_apply]

/-- The determinant vanishes throughout the Euclidean coefficient closure
of the one-product witness image. -/
theorem polarMatrix_det_one_product_closure
    (c : DegreeBox 3 1 → ℂ)
    (hc : c ∈ closure (Set.range fun p : TupleProgram 3 1 Unit => fun e => coordinates p ((), e))) :
    (polarMatrix (fun z => boxEval z c)).det = 0 := by
  let score (d : DegreeBox 3 1 → ℂ) := (polarMatrix (fun z => boxEval z d)).det
  have ht : Continuous score := by
    have hentry (i j : Fin 3) : Continuous (fun d : DegreeBox 3 1 → ℂ =>
        polarMatrix (fun z => boxEval z d) i j) :=
      (((boxEval_continuous _).sub (boxEval_continuous _)).sub
        (boxEval_continuous _)).add (boxEval_continuous _)
    unfold score
    simp only [Matrix.det_fin_three]
    fun_prop
  apply closure_minimal _ (isClosed_eq ht continuous_const) hc
  rintro _ ⟨p, rfl⟩
  change (polarMatrix (fun z => boxEval z (fun e => coordinates p ((), e)))).det = 0
  simp only [boxEval_output]
  exact polarMatrix_det_one_product p

end Incidence.ProductWitnessTangent
