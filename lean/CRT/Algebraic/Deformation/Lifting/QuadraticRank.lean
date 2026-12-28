module

public import CRT.Algebraic.Deformation.Lifting.ExactImage
public import CRT.Algebraic.Deformation.AffineTransport
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quadratic cost in a shared product bank

Start with `quadratic_exact_iff_rank` for one complex output or
`quadratic_tuple_iff_shared_budget` for joint outputs. Projection to
degree two also controls programs with higher-degree terms.
-/

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open scoped Topology Matrix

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

/-- Degree-one polynomials evaluate additively across directions. -/
theorem eval_linear_add {a : Polynomials r} (ha : a.IsHomogeneous 1) (x y : Fin r → ℂ) :
    eval (x + y) a = eval x a + eval y a := by
  simpa only [homogeneousComponent_eq_self ha] using eval_first_add a x y

/-- A homogeneous linear form contributes no constant term. -/
theorem eval_linear_zero {a : Polynomials r} (ha : a.IsHomogeneous 1) :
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

/-- A single schedule computes the shared products. Every output can
combine their registers using its own coefficients and affine part. -/
theorem quadratic_tuple_iff_shared_factors (f : ι → Polynomials r)
    (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (∃ p : TupleProgram r t ι, p.output = f) ↔
      ∃ a b : Fin t → Polynomials r, (∀ j, (a j).IsHomogeneous 1) ∧
        (∀ j, (b j).IsHomogeneous 1) ∧
        ∀ i, ∃ c : Fin t → ℂ, homogeneousComponent 2 (f i) =
          ∑ j, c j • (a j * b j) := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    choose a b ha hb hab using quadraticGenerators_factor p.program
    refine ⟨a,b,ha,hb,fun i => ?_⟩
    obtain ⟨c,hc⟩ := quadratic_output_sum p i
    exact ⟨c, by simpa only [hab] using hc⟩
  · rintro ⟨a,b,ha,hb,hc⟩
    have mem (g : Polynomials r) (hg : g.IsHomogeneous 1) :
        g ∈ (Program.empty : Program r 0).span := by
      simpa only [homogeneousComponent_eq_self hg] using first_mem_empty_span g
    obtain ⟨q,hq,hprod⟩ := (Program.empty : Program r 0).schedule
      (Finset.univ : Finset (Fin t)) (fun j => a j * b j)
      (fun j _ => ⟨a j, mem _ (ha j), b j, mem _ (hb j), rfl⟩)
    have hmem (i : ι) : f i ∈ q.span := by
      obtain ⟨c,he⟩ := hc i
      have hz : homogeneousComponent 0 (f i) ∈ (Program.empty : Program r 0).span := by
        rw [homogeneousComponent_zero, ← mul_one (C ((f i).coeff 0)), ← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Program.one_mem .empty)
      rw [degree_two_split (hf i), he]
      exact q.span.add_mem (hq (Submodule.add_mem _ hz (first_mem_empty_span (f i))))
        (q.span.sum_mem fun j hj => q.span.smul_mem _ (hprod j hj))
    obtain ⟨p,hp⟩ := tuple_of_mem_span q f (fun i => hmem i)
    have count : 0 + (Finset.univ : Finset (Fin t)).card = t := by simp
    exact (congrArg (fun k => ∃ p : TupleProgram r k ι, p.output = f) count).mp ⟨p,hp⟩

/-- Keep the constant, linear, and quadratic terms of a polynomial. -/
noncomputable def truncateTwo (f : Polynomials r) : Polynomials r :=
  (homogeneousComponent 0 f + homogeneousComponent 1 f) + homogeneousComponent 2 f

theorem truncateTwo_degree (f : Polynomials r) : (truncateTwo f).totalDegree ≤ 2 := by
  apply (totalDegree_add _ _).trans
  refine max_le ?_ (homogeneousComponent_isHomogeneous 2 f).totalDegree_le
  exact (totalDegree_add _ _).trans (max_le
    ((homogeneousComponent_isHomogeneous 0 f).totalDegree_le.trans (by decide))
    ((homogeneousComponent_isHomogeneous 1 f).totalDegree_le.trans (by decide)))

theorem truncateTwo_coeff (f : Polynomials r) (d : Fin r →₀ ℕ) :
    (truncateTwo f).coeff d = if d.degree ≤ 2 then f.coeff d else 0 := by
  have h : d.degree = 0 ∨ d.degree = 1 ∨ d.degree = 2 ∨ 2 < d.degree := by omega
  change lcoeff ℂ d ((_ + _) + _) = _
  simp only [map_add, lcoeff_apply, coeff_homogeneousComponent]
  rcases h with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · have h0 : d.degree ≠ 0 := by omega
    have h1 : d.degree ≠ 1 := by omega
    have h2 : d.degree ≠ 2 := by omega
    simp [h0,h1,h2,h.not_ge]

theorem truncateTwo_attainable (p : TupleProgram r t ι) :
    ∃ q : TupleProgram r t ι, q.output = fun i => truncateTwo (p.output i) := by
  apply (quadratic_tuple_iff_shared_factors _ (fun i => truncateTwo_degree (p.output i))).2
  choose a b ha hb hab using quadraticGenerators_factor p.program
  refine ⟨a,b,ha,hb,fun i => ?_⟩
  have hp : homogeneousComponent 2 (truncateTwo (p.output i)) =
      homogeneousComponent 2 (p.output i) := by
    ext d
    by_cases hd : d.degree = 2 <;>
      simp [coeff_homogeneousComponent, truncateTwo_coeff, hd]
  rw [hp]
  obtain ⟨c,hc⟩ := quadratic_output_sum p i
  exact ⟨c, by simpa only [hab] using hc⟩

/-- Projecting an arbitrary tuple to homogeneous degree two preserves
realizability at its original product budget. -/
theorem quadratic_projection_attainable (p : TupleProgram r t ι) :
    ∃ q : TupleProgram r t ι, q.output = fun i => homogeneousComponent 2 (p.output i) := by
  apply (quadratic_tuple_iff_shared_factors _
    (fun i => (homogeneousComponent_isHomogeneous 2 (p.output i)).totalDegree_le)).2
  choose a b ha hb hab using quadraticGenerators_factor p.program
  refine ⟨a,b,ha,hb,fun i => ?_⟩
  rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 2 (p.output i))]
  obtain ⟨c,hc⟩ := quadratic_output_sum p i
  exact ⟨c, by simpa only [hab] using hc⟩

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

/-- Linear extraction of the polar matrix by evaluations. -/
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

/-- A product of two linear forms contributes the symmetrized outer product. -/
theorem polarization_mul_linear {a b : Polynomials r}
    (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) (i j : Fin r) :
    polarization (a * b) i j =
      eval (Pi.single i 1) a * eval (Pi.single j 1) b +
      eval (Pi.single i 1) b * eval (Pi.single j 1) a := by
  change polarMatrix (fun z => eval z (a * b)) i j = _
  unfold polarMatrix
  simp only [map_mul, eval_linear_add ha, eval_linear_add hb, eval_linear_zero ha,
    eval_linear_zero hb]
  ring

/-- Recover the polynomial from a matrix representing twice its quadratic form. -/
noncomputable def matrixQuadratic : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Polynomials r where
  toFun M := ∑ i, ∑ j, (M i j / 2) • ((X i : Polynomials r) * X j)
  map_add' A B := by
    simp only [Matrix.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul, mul_div_assoc]

/-- Polarization determines a homogeneous complex quadratic. -/
theorem matrixQuadratic_polarization {f : Polynomials r} (hf : f.IsHomogeneous 2) :
    matrixQuadratic (polarization f) = f := by
  rw [← homogeneousComponent_eq_self hf]
  clear hf
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial d c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with hd
    · obtain ⟨e, he, hedeg⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
      obtain ⟨f, rfl⟩ := le_iff_exists_add.mp he
      have hfdeg : f.degree = 1 := by rw [map_add, hedeg] at hd; omega
      obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff e).mp hedeg
      obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff f).mp hfdeg
      rw [← show c * 1 = c by simp, ← monomial_mul_monomial, ← X_pow_eq_monomial, pow_one,
        ← C_mul_X_eq_monomial]
      rw [mul_assoc, ← smul_eq_C_mul, map_smul, map_smul]
      congr 1
      change (∑ u, ∑ v, (polarization ((X i : Polynomials r) * X j) u v / 2) •
        ((X u : Polynomials r) * X v)) = _
      simp_rw [polarization_mul_linear (isHomogeneous_X ℂ _) (isHomogeneous_X ℂ _), eval_X,
        add_div, add_smul, Finset.sum_add_distrib]
      simp [Pi.single_apply, mul_ite, ite_div, ite_smul, mul_comm,
        ← add_smul, show (2⁻¹ : ℂ) + 2⁻¹ = 1 by norm_num]
    · simp

/-- Swapping the two directions preserves the second difference. -/
theorem polarization_isSymm (f : Polynomials r) : (polarization f).IsSymm := by
  apply Matrix.ext
  intro i j
  change polarMatrix (fun z => eval z f) j i = polarMatrix (fun z => eval z f) i j
  unfold polarMatrix
  rw [add_comm (Pi.single j 1) (Pi.single i 1)]
  abel

/-- Orthogonal congruence, with the number of nonzero diagonal entries
counted by matrix rank. Degenerate forms are included. -/
theorem symmetric_diagonal_basis (M : Matrix (Fin r) (Fin r) ℂ) (hM : M.IsSymm) :
    ∃ (b : Module.Basis (Fin r) ℂ (Fin r → ℂ)) (d : Fin r → ℂ),
      M.toBilin'.toMatrix b = Matrix.diagonal d ∧
      Fintype.card {i // d i ≠ 0} = M.rank := by
  classical
  let B : LinearMap.BilinForm ℂ (Fin r → ℂ) := M.toBilin'
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hB : LinearMap.IsSymm B := by
    constructor
    intro x y
    change M.toBilin' x y = M.toBilin' y x
    simp only [Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hM.apply i j]
    ring
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := ℂ) (V := Fin r → ℂ) (B := B) hB
  have hd : Module.finrank ℂ (Fin r → ℂ) = r := by simp
  let e := finCongr hd
  let c := b.reindex e
  let d := fun i => B (c i) (c i)
  have he : B.toMatrix c = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases h : i = j
    · subst j
      simp [d]
    · rw [Matrix.diagonal_apply_ne _ h]
      simp only [c, Module.Basis.reindex_apply]
      exact hb (fun hij => h (e.symm.injective hij))
  let q := Pi.basisFun ℂ (Fin r)
  let T := q.toMatrix c
  let _ : Invertible T := q.invertibleToMatrix c
  have hT : IsUnit T.det := Matrix.isUnit_det_of_invertible T
  have hcong : Tᵀ * M * T = B.toMatrix c := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix q c B
    rw [LinearMap.BilinForm.toMatrix_basisFun] at h
    simpa [B, T] using h
  refine ⟨c, d, he, ?_⟩
  rw [← Matrix.rank_diagonal, ← he, ← hcong,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ hT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_transpose _ hT)]

/-- Encode a linear functional using its values on the standard basis. -/
noncomputable def polynomialOfLinear (l : (Fin r → ℂ) →ₗ[ℂ] ℂ) : Polynomials r :=
  ∑ i, C (l (Pi.single i 1)) * X i

/-- Encoding a functional uses only degree-one terms. -/
theorem polynomialOfLinear_homogeneous (l : (Fin r → ℂ) →ₗ[ℂ] ℂ) :
    (polynomialOfLinear l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).C_mul _

/-- Evaluating the coordinate encoding recovers the functional. -/
@[simp] theorem eval_polynomialOfLinear (l : (Fin r → ℂ) →ₗ[ℂ] ℂ) (x : Fin r → ℂ) :
    eval x (polynomialOfLinear l) = l x := by
  have hx : (∑ i : Fin r, x i • Pi.single i (1 : ℂ)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hx]
  simp only [polynomialOfLinear, map_sum, map_mul, eval_C, eval_X, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- A homogeneous quadratic is a sum of exactly rank-many indexed squares
of linear forms over the complex numbers. -/
theorem homogeneousQuadratic_squares {f : Polynomials r} (hf : f.IsHomogeneous 2) :
    ∃ l : Fin (polarization f).rank → Polynomials r,
      (∀ j, (l j).IsHomogeneous 1) ∧ f = ∑ j, l j ^ 2 := by
  classical
  let M := polarization f
  obtain ⟨b, d, hdiag, hcard⟩ := symmetric_diagonal_basis M (polarization_isSymm f)
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (d i / 2) (n := 2) (by decide)
  let g (i : Fin r) := polynomialOfLinear (s i • b.coord i)
  have hg (i : Fin r) : (g i).IsHomogeneous 1 := polynomialOfLinear_homogeneous _
  have hsum : f = ∑ i, g i ^ 2 := by
    apply IsHomogeneous.funext hf (IsHomogeneous.sum _ _ _ fun i _ => by simpa using (hg i).pow 2)
    intro x
    have hEval : eval x f = (M.toBilin' x x) / 2 := by
      rw [← matrixQuadratic_polarization hf, Matrix.toBilin'_apply]
      simp only [matrixQuadratic, LinearMap.coe_mk, AddHom.coe_mk, map_sum, smul_eq_C_mul,
        map_mul, eval_C, eval_X, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEval, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, hdiag]
    simp only [Matrix.mulVec_diagonal, dotProduct, Finset.sum_div, map_sum, map_pow, g,
      eval_polynomialOfLinear, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, mul_pow,
      hs]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let e : {i // d i ≠ 0} ≃ Fin M.rank := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => g (e.symm i).val, fun i => hg _, ?_⟩
  calc
    f = ∑ i, g i ^ 2 := hsum
    _ = ∑ i : {i // d i ≠ 0}, g i.val ^ 2 := ?_
    _ = _ := (e.symm.sum_comp (fun i => g i.val ^ 2)).symm
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => d i ≠ 0))
    (by simp) (fun i => g i ^ 2)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hdi : d i = 0 := by simpa using hi
  have hsi : s i = 0 := by simpa [hdi] using hs i
  simp [g, hsi, polynomialOfLinear]

/-- The polarization of the homogeneous quadratic component, even when the
full polynomial contains terms of higher degree. -/
noncomputable def quadraticPolarization (f : Polynomials r) : Matrix (Fin r) (Fin r) ℂ :=
  polarization (homogeneousComponent 2 f)

/-- Each shared register contributes at most two to the polar rank of any output. -/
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

/-- An arbitrary complex scalar quadratic costs half its polar rank rounded up. -/
theorem quadratic_exact_iff_rank {f : Polynomials r} (hf : f.totalDegree ≤ 2) :
    (∃ p : TupleProgram r t Unit, p.output () = f) ↔
      (quadraticPolarization f).rank ≤ 2 * t := by
  constructor
  · rintro ⟨p, rfl⟩
    exact quadraticPolarization_rank_le p ()
  · intro hr
    let q := homogeneousComponent 2 f
    let k := (quadraticPolarization f).rank
    obtain ⟨l, hl, he⟩ := homogeneousQuadratic_squares (homogeneousComponent_isHomogeneous 2 f)
    change Fin k → Polynomials r at l
    change ∀ j : Fin k, (l j).IsHomogeneous 1 at hl
    change q = ∑ j : Fin k, l j ^ 2 at he
    have hpad : ∃ g : Fin (t + t) → Polynomials r,
        (∀ j, (g j).IsHomogeneous 1) ∧ q = ∑ j, g j ^ 2 := by
      have hh : k + (t + t - k) = t + t := by dsimp [k]; omega
      have h : ∃ g : Fin (k + (t + t - k)) → Polynomials r,
          (∀ j, (g j).IsHomogeneous 1) ∧ q = ∑ j, g j ^ 2 := by
        refine ⟨Fin.addCases l (fun _ => 0), ?_, ?_⟩
        · apply Fin.addCases
          · intro j
            simpa only [Fin.addCases_left] using hl j
          · intro j
            simpa only [Fin.addCases_right] using (isHomogeneous_zero (Fin r) (R := ℂ) 1)
        · rw [Fin.sum_univ_add]
          simpa only [Fin.addCases_left, Fin.addCases_right, zero_pow (by decide : 2 ≠ 0),
            Finset.sum_const_zero, add_zero] using he
      exact (congrArg (fun n => ∃ g : Fin n → Polynomials r,
        (∀ j, (g j).IsHomogeneous 1) ∧ q = ∑ j, g j ^ 2) hh).mp h
    obtain ⟨g, hg, hq⟩ := hpad
    let u (j : Fin t) := g (Fin.castAdd t j)
    let v (j : Fin t) := g (Fin.natAdd t j)
    apply quadratic_output_of_factors hf
      (fun j => u j + C Complex.I * v j) (fun j => u j - C Complex.I * v j)
    · exact fun j => (hg _).add ((hg _).C_mul _)
    · exact fun j => (hg _).sub ((hg _).C_mul _)
    · change q = _
      rw [hq, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change u j ^ 2 + v j ^ 2 = (u j + C Complex.I * v j) * (u j - C Complex.I * v j)
      have hi : (C Complex.I : Polynomials r) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      linear_combination v j ^ 2 * hi

/-- A homogeneous complex quadric is a product of linear forms exactly at rank at most two. -/
theorem homogeneous_quadratic_factor_iff_rank {f : Polynomials r} (hf : f.IsHomogeneous 2) :
    (∃ a b : Polynomials r, a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧ f = a*b) ↔
    (quadraticPolarization f).rank ≤ 2 := by
  have he := @quadratic_exact_iff_rank r 1 f hf.totalDegree_le
  have hs := @quadratic_output_iff_factors r 1 f hf.totalDegree_le
  rw [show 2 = 2 * (1 : ℕ) by decide, ← he, hs, homogeneousComponent_eq_self hf]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simpa using h⟩
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨a 0,b 0,ha 0,hb 0,by simpa using h⟩

/-- A quadratic subspace fits a budget if it lies in the span of that
many homogeneous quadrics of polarization rank at most two. -/
def SharedQuadraticBudget (S : Submodule ℂ (Polynomials r)) (t : ℕ) : Prop :=
  ∃ g : Fin t → Polynomials r,
    (∀ j, (g j).IsHomogeneous 2 ∧ (quadraticPolarization (g j)).rank ≤ 2) ∧
      S ≤ Submodule.span ℂ (Set.range g)

theorem SharedQuadraticBudget.mono {S T : Submodule ℂ (Polynomials r)} (h : S ≤ T)
    (ht : SharedQuadraticBudget T t) : SharedQuadraticBudget S t := by
  obtain ⟨g,hg,hle⟩ := ht
  exact ⟨g,hg,h.trans hle⟩

/-- Simultaneous quadratic readouts are priced by one common rank-two dictionary. -/
theorem quadratic_tuple_iff_shared_budget (f : ι → Polynomials r)
    (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (∃ p : TupleProgram r t ι, p.output = f) ↔
      SharedQuadraticBudget (Submodule.span ℂ (Set.range (fun i => homogeneousComponent 2 (f i)))) t := by
  classical
  rw [quadratic_tuple_iff_shared_factors f hf]
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    let g (j : Fin t) := a j * b j
    refine ⟨g,fun j => ?_,Submodule.span_le.mpr ?_⟩
    · have hq : (g j).IsHomogeneous 2 := (ha j).mul (hb j)
      exact ⟨hq,(homogeneous_quadratic_factor_iff_rank hq).1 ⟨a j,b j,ha j,hb j,rfl⟩⟩
    · rintro _ ⟨i,rfl⟩
      obtain ⟨c,hc⟩ := he i
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c,hc.symm⟩
  · rintro ⟨g,hg,hle⟩
    choose a b ha hb hab using fun j => (homogeneous_quadratic_factor_iff_rank (hg j).1).2 (hg j).2
    refine ⟨a,b,ha,hb,fun i => ?_⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (hle (Submodule.subset_span (Set.mem_range_self i)))
    exact ⟨c,by simpa only [← hab] using hc.symm⟩

theorem SharedQuadraticBudget.dimension_le {S : Submodule ℂ (Polynomials r)}
    (h : SharedQuadraticBudget S t) : Module.finrank ℂ S ≤ t := by
  obtain ⟨g,_,hle⟩ := h
  let := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  apply (Submodule.finrank_mono hle).trans
  change Set.finrank ℂ (Set.range g) ≤ t
  simpa using finrank_range_le_card g

/-- The resource depends only on the span of the quadratic components. -/
theorem quadratic_tuple_budget_same_span (f : ι → Polynomials r) (g : κ → Polynomials r)
    (hf : ∀ i, (f i).totalDegree ≤ 2) (hg : ∀ i, (g i).totalDegree ≤ 2)
    (hs : Submodule.span ℂ (Set.range (fun i => homogeneousComponent 2 (f i))) =
      Submodule.span ℂ (Set.range (fun i => homogeneousComponent 2 (g i)))) :
    (∃ p : TupleProgram r t ι, p.output = f) ↔
      ∃ p : TupleProgram r t κ, p.output = g := by
  rw [quadratic_tuple_iff_shared_budget f hf,quadratic_tuple_iff_shared_budget g hg,hs]

/-- Every homogeneous member of a shared space obeys the scalar rank bound. -/
theorem SharedQuadraticBudget.rank_le {S : Submodule ℂ (Polynomials r)}
    (h : SharedQuadraticBudget S t) {f : Polynomials r} (hf : f.IsHomogeneous 2) (hm : f ∈ S) :
    (quadraticPolarization f).rank ≤ 2*t := by
  apply (quadratic_exact_iff_rank hf.totalDegree_le).1
  have he : ∃ p : TupleProgram r t Unit, p.output = fun _ => f := by
    apply (quadratic_tuple_iff_shared_budget (fun _ : Unit => f) (fun _ => hf.totalDegree_le)).2
    apply h.mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    change homogeneousComponent 2 f ∈ S
    rwa [homogeneousComponent_eq_self hf]
  obtain ⟨p,hp⟩ := he
  exact ⟨p,congrFun hp ()⟩

/-- Ordered quadratic monomials give a finite universal budget,
including the empty input case. -/
theorem SharedQuadraticBudget.of_homogeneous (S : Submodule ℂ (Polynomials r))
    (hs : ∀ q ∈ S, q.IsHomogeneous 2) : SharedQuadraticBudget S (r*r) := by
  let e : Fin r × Fin r ≃ Fin (r*r) := finProdFinEquiv
  let g (j : Fin (r*r)) : Polynomials r := X (e.symm j).1 * X (e.symm j).2
  refine ⟨g,fun j => ?_,?_⟩
  · have h₁ := isHomogeneous_X ℂ (e.symm j).1
    have h₂ := isHomogeneous_X ℂ (e.symm j).2
    exact ⟨h₁.mul h₂,(homogeneous_quadratic_factor_iff_rank (h₁.mul h₂)).1
      ⟨_,_,h₁,h₂,rfl⟩⟩
  · intro q hq
    have hrec := matrixQuadratic_polarization (hs q hq)
    rw [← hrec]
    change (∑ u, ∑ v, (polarization q u v / 2) • ((X u : Polynomials r) * X v)) ∈ _
    apply Submodule.sum_mem
    intro u _
    apply Submodule.sum_mem
    intro v _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨e (u,v),by simp [g]⟩

theorem sharedQuadraticBudget_dimension_iff {S : Submodule ℂ (Polynomials r)}
    (t : ℕ) (ht : Module.finrank ℂ S = t) :
    SharedQuadraticBudget S t ↔
      ∃ g : Fin t → Polynomials r, LinearIndependent ℂ g ∧
        (∀ j, (g j).IsHomogeneous 2 ∧ (quadraticPolarization (g j)).rank ≤ 2) ∧
        Submodule.span ℂ (Set.range g) = S := by
  constructor
  · rintro ⟨g,hg,hle⟩
    let := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
    have he := Submodule.eq_of_le_of_finrank_le hle
      ((finrank_range_le_card g).trans_eq (by simpa using ht.symm))
    refine ⟨g,linearIndependent_iff_card_eq_finrank_span.mpr ?_,hg,he.symm⟩
    change Fintype.card (Fin t) = Module.finrank ℂ (Submodule.span ℂ (Set.range g))
    rw [← he, ht, Fintype.card_fin]
  · rintro ⟨g,_,hg,rfl⟩
    exact ⟨g,hg,le_rfl⟩

/-- Two independent homogeneous outputs admit two shared products exactly
when their pencil has a basis of quadrics of rank at most two. -/
theorem quadratic_pencil_iff_rank_two_basis (f : Fin 2 → Polynomials r)
    (hf : ∀ i, (f i).IsHomogeneous 2) (hi : LinearIndependent ℂ f) :
    (∃ p : TupleProgram r 2 (Fin 2), p.output = f) ↔
      ∃ g : Fin 2 → Polynomials r, LinearIndependent ℂ g ∧
        (∀ j, (g j).IsHomogeneous 2 ∧ (quadraticPolarization (g j)).rank ≤ 2) ∧
        Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range f) := by
  classical
  rw [quadratic_tuple_iff_shared_factors f (fun i => (hf i).totalDegree_le)]
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    let g (j : Fin 2) := a j * b j
    have hle : Submodule.span ℂ (Set.range f) ≤ Submodule.span ℂ (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨w,hw⟩ := h i
      rw [homogeneousComponent_eq_self (hf i)] at hw
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨w,hw.symm⟩
    let := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
    have eq := Submodule.eq_of_le_of_finrank_le hle
      ((finrank_range_le_card g).trans_eq (finrank_span_eq_card hi).symm)
    refine ⟨g, linearIndependent_iff_card_eq_finrank_span.mpr ?_, fun j => ?_, eq.symm⟩
    · change Fintype.card (Fin 2) = Module.finrank ℂ (Submodule.span ℂ (Set.range g))
      rw [← eq, finrank_span_eq_card hi]
    · have hq : (g j).IsHomogeneous 2 := (ha j).mul (hb j)
      exact ⟨hq,(homogeneous_quadratic_factor_iff_rank hq).1 ⟨a j,b j,ha j,hb j,rfl⟩⟩
  · rintro ⟨g,_,hg,he⟩
    choose a b ha hb hab using fun j => (homogeneous_quadratic_factor_iff_rank (hg j).1).2 (hg j).2
    refine ⟨a,b,ha,hb,fun i => ?_⟩
    rw [homogeneousComponent_eq_self (hf i)]
    have hm : f i ∈ Submodule.span ℂ (Set.range g) := he ▸
      Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
    exact ⟨c,by simpa only [← hab] using hc.symm⟩

theorem quadratic_minimum_budget {f : Polynomials r} (hf : f.totalDegree ≤ 2) :
    IsLeast {t | ∃ p : TupleProgram r t Unit, p.output () = f}
      (((quadraticPolarization f).rank + 1) / 2) := by
  constructor
  · apply (quadratic_exact_iff_rank hf).mpr
    omega
  · intro t ht
    have h := (quadratic_exact_iff_rank hf).mp ht
    omega

/-- Coefficients of an arbitrary scalar output in a common ambient box. -/
noncomputable def coefficientsInBox (f : Polynomials r) : DegreeBox r ambient → ℂ :=
  fun e => f.coeff (boxExponent e)

noncomputable def polynomialFromBox (c : DegreeBox r ambient → ℂ) : Polynomials r :=
  ∑ e, monomial (boxExponent e) (c e)

theorem coefficientsInBox_fromBox (c : DegreeBox r ambient → ℂ) :
    coefficientsInBox (polynomialFromBox c) = c := by
  classical
  funext e
  unfold coefficientsInBox polynomialFromBox
  rw [coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    rw [coeff_monomial]
    exact ite_eq_right (fun h => hj ((boxExponent_injective r ambient) (by aesop)))
  · simp

theorem polynomialFromBox_coefficientsInBox {f : Polynomials r}
    (hf : f.totalDegree ≤ 2 ^ ambient) :
    polynomialFromBox (coefficientsInBox (ambient := ambient) f) = f := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases h : ∃ e : DegreeBox r ambient, boxExponent e = m
  · obtain ⟨e, rfl⟩ := h
    exact congrFun (coefficientsInBox_fromBox (coefficientsInBox f)) e
  · rw [show f.coeff m = 0 from by
      by_contra hn
      exact h (supported_in_box hf hn)]
    unfold polynomialFromBox
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [coeff_monomial]
    exact ite_eq_right (fun he => h ⟨e, by aesop⟩)

theorem polynomialFromBox_degree_two {c : DegreeBox r ambient → ℂ}
    (hc : ∀ e, 2 < (boxExponent e).degree → c e = 0) :
    (polynomialFromBox c).totalDegree ≤ 2 := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  by_contra hn
  have hne := mem_support_iff.mp hm
  unfold polynomialFromBox at hne
  rw [coeff_sum] at hne
  apply hne
  apply Finset.sum_eq_zero
  intro e _
  rw [coeff_monomial]
  split_ifs with he
  · apply hc
    rw [he]
    change ¬ m.degree ≤ 2 at hn
    exact Nat.lt_of_not_ge hn
  · rfl

/-- Read an actual output in a chosen ambient box independently of its budget. -/
noncomputable def scalarCoordinatesIn (ambient : ℕ) (p : TupleProgram r t Unit) :
    DegreeBox r ambient → ℂ :=
  coefficientsInBox (p.output ())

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

private theorem select_columns {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ cols : Fin k → n, (M.submatrix id cols).rank = k := by
  classical
  obtain ⟨b, hb, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range M.col)
  rw [Matrix.rank_eq_finrank_span_cols] at hk
  let e := Fin.castLEEmb hk
  have hmem (j : Fin k) : b (e j) ∈ Set.range M.col := hb (e j)
  choose cols hc using hmem
  have hcol : (M.submatrix id cols).col = b ∘ e := funext hc
  refine ⟨cols, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols, hcol, finrank_span_eq_card (hi.comp e e.injective),
    Fintype.card_fin]

theorem rank_le_iff_minors_zero {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (k : ℕ) :
    M.rank ≤ k ↔ ∀ (rows : Fin (k + 1) → m) (cols : Fin (k + 1) → n),
      (M.submatrix rows cols).det = 0 := by
  constructor
  · intro h rows cols
    by_contra hn
    have hh := (Matrix.rank_submatrix_le M rows cols).trans h
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hh
    omega
  · intro h
    by_contra hn
    obtain ⟨cols, hc⟩ := select_columns M (k := k + 1) (by omega)
    have htr : ((M.submatrix id cols)ᵀ).rank = k + 1 := by
      rw [Matrix.rank_transpose, hc]
    obtain ⟨rows, hr⟩ := select_columns (M.submatrix id cols)ᵀ (k := k + 1) htr.ge
    have hrc : (M.submatrix rows cols).rank = k + 1 := by
      rw [← Matrix.rank_transpose]
      exact hr
    have hu : IsUnit (M.submatrix rows cols) :=
      Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
        (by simpa using hrc))
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero (h rows cols)

/-- A polynomial minor in a fixed ambient box. Its entries use only the
total degree two coefficients, even if the box stores higher degrees. -/
noncomputable def quadraticMinorPolynomial (rows cols : Fin (2 * t + 1) → Fin r) :
    MvPolynomial (DegreeBox r ambient) ℂ :=
  ((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).det

theorem eval_quadraticMinorPolynomial_coefficients (hbox : 2 ≤ 2 ^ ambient)
    (f : Polynomials r) (rows cols : Fin (2 * t + 1) → Fin r) :
    eval (coefficientsInBox (ambient := ambient) f) (quadraticMinorPolynomial rows cols) =
      ((quadraticPolarization f).submatrix rows cols).det := by
  have he (z : Fin r → ℂ) :
      eval (coefficientsInBox (ambient := ambient) f) (quadraticBoxEval z) =
        eval z (homogeneousComponent 2 f) := by
    rw [← boxEval_polynomial (t := ambient)
      ((homogeneousComponent_isHomogeneous 2 f).totalDegree_le.trans hbox) z]
    unfold quadraticBoxEval boxEval
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : (boxExponent e).degree = 2 <;>
      simp [h, coefficientsInBox, coeff_homogeneousComponent]
  have hm : (quadraticPolarization f).submatrix rows cols =
      (((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).map
        (eval (coefficientsInBox (ambient := ambient) f))) := by
    apply Matrix.ext
    intro u v
    change polarMatrix (fun z => eval z (homogeneousComponent 2 f)) (rows u) (cols v) =
      eval (coefficientsInBox (ambient := ambient) f) (polarMatrix (@quadraticBoxEval r ambient) (rows u) (cols v))
    simp only [polarMatrix, map_sub, map_add, he]
  rw [quadraticMinorPolynomial, RingHom.map_det]
  change (((polarMatrix (@quadraticBoxEval r ambient)).submatrix rows cols).map
    (eval (coefficientsInBox (ambient := ambient) f))).det = _
  rw [← hm]
theorem eval_quadraticMinorPolynomial (hbox : 2 ≤ 2 ^ ambient)
    (p : TupleProgram r t Unit) (rows cols : Fin (2 * t + 1) → Fin r) :
    eval (scalarCoordinatesIn ambient p) (quadraticMinorPolynomial rows cols) = 0 := by
  rw [scalarCoordinatesIn, eval_quadraticMinorPolynomial_coefficients hbox]
  exact (rank_le_iff_minors_zero _ _).mp (quadraticPolarization_rank_le p ()) rows cols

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

/-- The common-box coefficient image of actual outputs of degree at most two. -/
noncomputable def quadraticCoordinates (r t ambient : ℕ) : Set (DegreeBox r ambient → ℂ) :=
  (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p) ''
    {p | (p.output ()).totalDegree ≤ 2}

/-- Polynomial-equation closure in the fixed scalar coefficient box. -/
noncomputable def scalarEquationClosure (S : Set (DegreeBox r ambient → ℂ)) :
    Set (DegreeBox r ambient → ℂ) :=
  {c | ∀ F : MvPolynomial (DegreeBox r ambient) ℂ,
    (∀ d ∈ S, eval d F = 0) → eval c F = 0}

theorem closure_subset_scalarEquationClosure (S : Set (DegreeBox r ambient → ℂ)) :
    closure S ⊆ scalarEquationClosure S := by
  intro c hc F hF
  have hcont : Continuous fun x => eval x F := by
    simp only [eval_eq]
    fun_prop
  exact closure_minimal (fun x hx => hF x hx) (isClosed_eq hcont continuous_const) hc

theorem mem_quadraticCoordinates_iff (hbox : 2 ≤ 2 ^ ambient)
    (c : DegreeBox r ambient → ℂ) :
    c ∈ quadraticCoordinates r t ambient ↔
      (∀ e, 2 < (boxExponent e).degree → c e = 0) ∧
      ∀ rows cols : Fin (2 * t + 1) → Fin r, eval c (quadraticMinorPolynomial rows cols) = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun e => scalarCoordinatesIn_vanish_high p hp e,
      eval_quadraticMinorPolynomial hbox p⟩
  · rintro ⟨hhigh, hminors⟩
    let f := polynomialFromBox c
    have hf : f.totalDegree ≤ 2 := polynomialFromBox_degree_two hhigh
    have hc : coefficientsInBox f = c := coefficientsInBox_fromBox c
    have hr : (quadraticPolarization f).rank ≤ 2 * t := by
      apply (rank_le_iff_minors_zero _ _).mpr
      intro rows cols
      rw [← eval_quadraticMinorPolynomial_coefficients hbox f, hc]
      exact hminors rows cols
    obtain ⟨p, hp⟩ := (quadratic_exact_iff_rank hf).mpr hr
    refine ⟨p, ?_, ?_⟩
    · change (p.output ()).totalDegree ≤ 2
      rwa [hp]
    · change coefficientsInBox (p.output ()) = c
      rw [hp, hc]

theorem quadratic_equationClosure_eq (hbox : 2 ≤ 2 ^ ambient) :
    scalarEquationClosure (quadraticCoordinates r t ambient) = quadraticCoordinates r t ambient := by
  apply Set.Subset.antisymm
  · intro c hc
    apply (mem_quadraticCoordinates_iff hbox c).mpr
    refine ⟨fun e he => ?_, fun rows cols => ?_⟩
    · simpa using hc (X e) (fun d hd => by
        rw [eval_X]
        exact ((mem_quadraticCoordinates_iff hbox d).mp hd).1 e he)
    · exact hc _ fun d hd => ((mem_quadraticCoordinates_iff hbox d).mp hd).2 rows cols
  · intro c hc F hF
    exact hF c hc

theorem quadratic_euclideanClosure_eq (hbox : 2 ≤ 2 ^ ambient) :
    closure (quadraticCoordinates r t ambient) = quadraticCoordinates r t ambient := by
  apply Set.Subset.antisymm _ subset_closure
  exact (closure_subset_scalarEquationClosure _).trans (quadratic_equationClosure_eq hbox).le

/-- Even the unrestricted output image gives no extra quadratic points in its
equation closure. The statement uses common-box projections. If the ambient
box bound dominates the output degree bound, the projections recover full outputs. -/
theorem quadratic_inter_unrestricted_equationClosure (hbox : 2 ≤ 2 ^ ambient) :
    scalarEquationClosure
      (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p)) ∩
      {c | ∀ e, 2 < (boxExponent e).degree → c e = 0} =
      quadraticCoordinates r t ambient := by
  apply Set.Subset.antisymm
  · rintro c ⟨hc, hdeg⟩
    apply (mem_quadraticCoordinates_iff hbox c).mpr
    exact ⟨hdeg, fun rows cols => hc _ fun _ ⟨p, hp⟩ =>
      hp ▸ eval_quadraticMinorPolynomial hbox p rows cols⟩
  · rintro c ⟨p, hp, rfl⟩
    exact ⟨fun F hF => hF _ ⟨p, rfl⟩, fun e =>
      scalarCoordinatesIn_vanish_high p hp e⟩

theorem quadratic_inter_unrestricted_euclideanClosure (hbox : 2 ≤ 2 ^ ambient) :
    closure (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p)) ∩
      {c | ∀ e, 2 < (boxExponent e).degree → c e = 0} =
      quadraticCoordinates r t ambient := by
  apply Set.Subset.antisymm
  · rw [← quadratic_inter_unrestricted_equationClosure hbox]
    exact Set.inter_subset_inter_left _ (closure_subset_scalarEquationClosure _)
  · rintro c ⟨p, hp, rfl⟩
    exact ⟨subset_closure ⟨p, rfl⟩, fun e => scalarCoordinatesIn_vanish_high p hp e⟩

theorem scalarCoordinatesIn_recovers_output (p : TupleProgram r t Unit)
    (h : 2 ^ t ≤ 2 ^ ambient) : polynomialFromBox (scalarCoordinatesIn ambient p) = p.output () :=
  polynomialFromBox_coefficientsInBox ((output_degree_bound p ()).trans h)

theorem quadraticCoordinates_mono (r ambient : ℕ) :
    Monotone (fun t => quadraticCoordinates r t ambient) := by
  apply monotone_nat_of_le_succ
  intro t c hc
  rcases hc with ⟨p, hp, rfl⟩
  refine ⟨padProgram p, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, padProgram_output] using hp
  · change coefficientsInBox ((padProgram p).output ()) = coefficientsInBox (p.output ())
    rw [padProgram_output]

/-- A quadratic output has no Euclidean border advantage, measured in one
fixed coefficient box. For each budget whose degree bound fits the box, this
uses full output coordinates by `scalarCoordinatesIn_recovers_output`. -/
theorem quadratic_border_iff_exact {f : Polynomials r}
    (hf : f.totalDegree ≤ 2) (hbox : 2 ≤ 2 ^ ambient) :
    (coefficientsInBox (ambient := ambient) f ∈
      closure (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p))) ↔
      ∃ p : TupleProgram r t Unit, p.output () = f := by
  constructor
  · intro hc
    have hz (e : DegreeBox r ambient) (he : 2 < (boxExponent e).degree) :
        coefficientsInBox f e = 0 := coeff_eq_zero_of_totalDegree_lt (hf.trans_lt he)
    have hh : coefficientsInBox (ambient := ambient) f ∈ quadraticCoordinates r t ambient :=
      (quadratic_inter_unrestricted_euclideanClosure hbox).le ⟨hc, hz⟩
    obtain ⟨p, hp, he⟩ := hh
    refine ⟨p, ?_⟩
    change coefficientsInBox (p.output ()) = coefficientsInBox (ambient := ambient) f at he
    have hdeg : (p.output ()).totalDegree ≤ 2 := hp
    simpa only [polynomialFromBox_coefficientsInBox (hdeg.trans hbox),
      polynomialFromBox_coefficientsInBox (hf.trans hbox)] using congrArg polynomialFromBox he
  · rintro ⟨p, hp⟩
    refine subset_closure ⟨p, ?_⟩
    change coefficientsInBox (p.output ()) = coefficientsInBox f
    rw [hp]

theorem quadratic_minimum_border_budget {f : Polynomials r}
    (hf : f.totalDegree ≤ 2) (hbox : 2 ≤ 2 ^ ambient) :
    IsLeast {t | coefficientsInBox (ambient := ambient) f ∈
      closure (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p))}
      (((quadraticPolarization f).rank + 1) / 2) := by
  have he : {t | coefficientsInBox (ambient := ambient) f ∈
      closure (Set.range (fun p : TupleProgram r t Unit => scalarCoordinatesIn ambient p))} =
      {t | ∃ p : TupleProgram r t Unit, p.output () = f} := by
    ext t
    exact quadratic_border_iff_exact hf hbox
  rw [he]
  exact quadratic_minimum_budget hf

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
