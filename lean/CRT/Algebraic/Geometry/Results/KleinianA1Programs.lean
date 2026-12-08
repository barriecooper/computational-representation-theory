module

public import CRT.Algebraic.Geometry.Results.KleinianA1

@[expose] public section

namespace Incidence.KleinianA1

open MvPolynomial
open scoped BigOperators
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

noncomputable def invariantTuple : Fin 3 → Polynomials 2 :=
  ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

noncomputable def projectionX : Fin 3 → Polynomials 2 :=
  ![X 0, X 0 * X 1, X 0 * X 1 ^ 2]

noncomputable def projectionY : Fin 3 → Polynomials 2 :=
  ![X 0 * X 1 ^ 2, X 0 * X 1, X 0]

theorem invariant_evaluation (x y : ℂ) :
    (eval ![x, y] (invariantTuple 0), eval ![x, y] (invariantTuple 1),
        eval ![x, y] (invariantTuple 2)) =
      ((invariantMap x y).u, (invariantMap x y).w, (invariantMap x y).v) := by
  simp [invariantTuple, invariantMap]

theorem projectionX_evaluation (a b : ℂ) :
    (eval ![a, b] (projectionX 0), eval ![a, b] (projectionX 1), eval ![a, b] (projectionX 2)) =
      ((chartX a b).base.u, (chartX a b).base.w, (chartX a b).base.v) := by
  simp [projectionX, chartX]

theorem projectionY_evaluation (c d : ℂ) :
    (eval ![c, d] (projectionY 0), eval ![c, d] (projectionY 1), eval ![c, d] (projectionY 2)) =
      ((chartY c d).base.u, (chartY c d).base.w, (chartY c d).base.v) := by
  simp [projectionY, chartY]

private noncomputable def invariantExponents : Fin 3 → (Fin 2 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2]

private theorem invariant_monomials (i : Fin 3) :
    invariantTuple i = monomial (invariantExponents i) 1 := by
  fin_cases i
  · exact X_pow_eq_monomial
  · change (X (0 : Fin 2) * X 1 : Polynomials 2) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1
    rw [X, X, monomial_mul_monomial, one_mul]
  · exact X_pow_eq_monomial

private theorem invariant_independent : LinearIndependent ℂ invariantTuple := by
  have hinj : Function.Injective invariantExponents := by
    intro i j h
    have he := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    fin_cases i <;> fin_cases j <;>
      norm_num [invariantExponents, Finsupp.single_apply] at he <;> rfl
  simpa only [Function.comp_def, coe_basisMonomials, ← invariant_monomials] using
    (basisMonomials (Fin 2) ℂ).linearIndependent.comp invariantExponents hinj

theorem invariant_exact :
    (∃ p : TupleProgram 2 3 (Fin 3), p.output = invariantTuple) ∧
      ∀ (n : ℕ) (p : TupleProgram 2 n (Fin 3)), p.output = invariantTuple → 3 ≤ n := by
  constructor
  · let p : Program 2 0 := Program.empty
    have h := p.schedule (Finset.univ : Finset (Fin 3)) invariantTuple (fun i _ => by
      fin_cases i
      · exact ⟨_, p.input_mem 0, _, p.input_mem 0, pow_two _⟩
      · exact ⟨_, p.input_mem 0, _, p.input_mem 1, rfl⟩
      · exact ⟨_, p.input_mem 1, _, p.input_mem 1, pow_two _⟩)
    rw [Finset.card_univ, Fintype.card_fin, Nat.zero_add] at h
    obtain ⟨q, _, hq⟩ := h
    exact tuple_of_mem_span q _ (fun i => hq i (Finset.mem_univ _))
  · intro n p hp
    have hdeg (i : Fin 3) : (p.output i).IsHomogeneous 2 := by
      rw [hp, invariant_monomials]
      apply isHomogeneous_monomial
      fin_cases i <;> simp [invariantExponents]
    have h := card_le_products_of_independent_quadratics p hdeg (hp ▸ invariant_independent)
    simpa using h

private theorem eval_monomial_pair (z : Fin 2 → ℂ) (e : Fin 2 →₀ ℕ) (c : ℂ) :
    eval z (monomial e c) = c * (z 0 ^ e 0 * z 1 ^ e 1) := by
  have he : Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) = e := by
    ext i
    fin_cases i <;> simp
  rw [eval_monomial]
  congr 1
  nth_rw 1 [← he]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i (n : ℕ) => z i ^ n) (pow_zero _),
    Finsupp.prod_single_index (h := fun i (n : ℕ) => z i ^ n) (pow_zero _)]

private theorem eval_sign (P : Polynomials 2) (z : Fin 2 → ℂ) :
    eval z (aeval (fun i => -X i) P) = eval (fun i => -z i) P := by
  rw [eval_substitution]
  simp

private theorem invariant_average_monomial (e : Fin 2 →₀ ℕ) (c : ℂ) :
    ∃ Q : Polynomials 3,
      aeval invariantTuple Q = monomial e c + aeval (fun i => -X i) (monomial e c) := by
  rcases Nat.even_or_odd (e 0 + e 1) with he | ho
  · obtain ⟨a, b, k, _, h⟩ := invariant_monomial_factors (e 0) (e 1) he
    refine ⟨C (2 * c) * (X 0 ^ a * X 1 ^ k * X 2 ^ b), ?_⟩
    apply MvPolynomial.funext
    intro z
    rw [eval_substitution, map_add, eval_sign, eval_monomial_pair, eval_monomial_pair]
    have hs : (-z 0) ^ e 0 * (-z 1) ^ e 1 = z 0 ^ e 0 * z 1 ^ e 1 := by
      rw [monomial_sign_value, he.neg_one_pow, one_mul]
    simp [invariantTuple, hs, h (z 0) (z 1)]
    ring
  · refine ⟨0, ?_⟩
    apply MvPolynomial.funext
    intro z
    rw [map_zero, map_zero, map_add, eval_sign, eval_monomial_pair, eval_monomial_pair]
    rw [monomial_sign_value, ho.neg_one_pow]
    ring

/-- Every polynomial fixed by simultaneous sign reversal is a polynomial
in the three displayed quadratic generators. -/
theorem invariant_polynomial_generation (P : Polynomials 2)
    (h : ∀ z : Fin 2 → ℂ, eval (fun i => -z i) P = eval z P) :
    ∃ Q : Polynomials 3, aeval invariantTuple Q = P := by
  classical
  let sign : Polynomials 2 →ₐ[ℂ] Polynomials 2 := aeval (fun i => -X i)
  have hsign : sign P = P := MvPolynomial.funext (fun z => (eval_sign P z).trans (h z))
  choose Q hQ using fun e => invariant_average_monomial e (P.coeff e)
  refine ⟨C (1 / 2) * ∑ e ∈ P.support, Q e, ?_⟩
  rw [map_mul, aeval_C, algebraMap_eq, map_sum]
  simp_rw [hQ]
  change C (1 / 2) * (∑ e ∈ P.support, (monomial e (P.coeff e) + sign (monomial e (P.coeff e)))) = P
  rw [Finset.sum_add_distrib, ← map_sum, ← P.as_sum, hsign, ← MvPolynomial.smul_eq_C_mul,
    smul_add, ← add_smul]
  norm_num

private theorem chart_block : ∃ p : Program 2 2,
    X (0 : Fin 2) * X 1 ∈ p.span ∧ X (0 : Fin 2) * X 1 ^ 2 ∈ p.span := by
  obtain ⟨p, hp⟩ := PlaneBlowup.projectionX_exact.1
  let f := p.readout 1
  have hf : p.program.output f = X 0 * X 1 := congrFun hp 1
  obtain ⟨g, hg⟩ := (p.program.mem_span_iff _).mp (p.program.input_mem 1)
  refine ⟨p.program.push f g, p.program.span_push f g
    ((p.program.mem_span_iff _).mpr ⟨f, hf⟩), ?_⟩
  have h := p.program.product_mem f g
  rw [hf, hg, mul_assoc, ← pow_two] at h
  exact h

private theorem chart_lower (p : Program 2 n) (f : AffineForm 2 n)
    (h : p.output f = X 0 * X 1 ^ 2) : 2 ≤ n := by
  have hdeg : ((X (0 : Fin 2) * X 1 ^ 2 : Polynomials 2)).totalDegree = 3 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul, totalDegree_monomial _ one_ne_zero]
    change (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 2).degree = 3
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  have hd := p.output_degree_le f
  rw [h, hdeg] at hd
  by_contra! hn
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl <;> norm_num at hd

theorem projectionX_exact :
    (∃ p : TupleProgram 2 2 (Fin 3), p.output = projectionX) ∧
      ∀ (n : ℕ) (p : TupleProgram 2 n (Fin 3)), p.output = projectionX → 2 ≤ n := by
  constructor
  · obtain ⟨p, h₁, h₂⟩ := chart_block
    apply tuple_of_mem_span p
    intro i
    fin_cases i
    · exact p.input_mem 0
    · exact h₁
    · exact h₂
  · intro n p hp
    exact chart_lower p.program (p.readout 2) (congrFun hp 2)

theorem projectionY_exact :
    (∃ p : TupleProgram 2 2 (Fin 3), p.output = projectionY) ∧
      ∀ (n : ℕ) (p : TupleProgram 2 n (Fin 3)), p.output = projectionY → 2 ≤ n := by
  constructor
  · obtain ⟨p, h₁, h₂⟩ := chart_block
    apply tuple_of_mem_span p
    intro i
    fin_cases i
    · exact h₂
    · exact h₁
    · exact p.input_mem 0
  · intro n p hp
    exact chart_lower p.program (p.readout 0) (congrFun hp 0)

end Incidence.KleinianA1
