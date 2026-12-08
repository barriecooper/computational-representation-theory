module

public import CRT.Algebraic.Geometry.Results.PlaneBlowup

@[expose] public section

namespace Incidence.PlaneBlowup

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

noncomputable def projectionX : Fin 2 → Polynomials 2 :=
  ![X 0, X 0 * X 1]

noncomputable def projectionY : Fin 2 → Polynomials 2 :=
  ![X 0 * X 1, X 1]

noncomputable def readingX : Fin 2 → Polynomials 2 := ![1, X 1]

noncomputable def readingY : Fin 2 → Polynomials 2 := ![X 0, 1]

theorem projectionX_evaluation (s u : ℂ) :
    (eval ![s, u] (projectionX 0), eval ![s, u] (projectionX 1)) =
      projection (chartX s u) := by
  simp [projectionX, projection, chartX]

theorem projectionY_evaluation (v t : ℂ) :
    (eval ![v, t] (projectionY 0), eval ![v, t] (projectionY 1)) =
      projection (chartY v t) := by
  simp [projectionY, projection, chartY]

theorem readingX_evaluation (s u : ℂ) :
    (eval ![s, u] (readingX 0), eval ![s, u] (readingX 1)) = (1, u) := by
  simp [readingX]

theorem readingY_evaluation (v t : ℂ) :
    (eval ![v, t] (readingY 0), eval ![v, t] (readingY 1)) = (v, 1) := by
  simp [readingY]

theorem readingX_zero_products : ∃ p : TupleProgram 2 0 (Fin 2), p.output = readingX := by
  apply tuple_of_mem_span Program.empty
  intro i
  fin_cases i
  · exact Program.empty.one_mem
  · exact Program.empty.input_mem 1

theorem readingY_zero_products : ∃ p : TupleProgram 2 0 (Fin 2), p.output = readingY := by
  apply tuple_of_mem_span Program.empty
  intro i
  fin_cases i
  · exact Program.empty.input_mem 0
  · exact Program.empty.one_mem

private theorem chart_product_block :
    ∃ p : Program 2 1, X (0 : Fin 2) * X 1 ∈ p.span := by
  let p : Program 2 0 := Program.empty
  obtain ⟨f, hf⟩ := (p.mem_span_iff (X 0)).mp (p.input_mem 0)
  obtain ⟨g, hg⟩ := (p.mem_span_iff (X 1)).mp (p.input_mem 1)
  refine ⟨p.push f g, ?_⟩
  rw [← hf, ← hg]
  exact p.product_mem f g

private theorem chart_product_degree : ((X (0 : Fin 2) * X 1 : Polynomials 2)).totalDegree = 2 := by
  rw [X, X, monomial_mul_monomial, one_mul, totalDegree_monomial _ one_ne_zero]
  change (Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single 1 1).degree = 2
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

private theorem chart_product_lower (p : Program 2 n) (f : AffineForm 2 n)
    (h : p.output f = X 0 * X 1) : 1 ≤ n := by
  by_contra! hn
  obtain rfl : n = 0 := by omega
  have hd := p.output_degree_le f
  rw [h, chart_product_degree] at hd
  norm_num at hd

theorem projectionX_exact :
    (∃ p : TupleProgram 2 1 (Fin 2), p.output = projectionX) ∧
      ∀ (n : ℕ) (p : TupleProgram 2 n (Fin 2)), p.output = projectionX → 1 ≤ n := by
  constructor
  · obtain ⟨p, hp⟩ := chart_product_block
    apply tuple_of_mem_span p
    intro i
    fin_cases i
    · exact p.input_mem 0
    · exact hp
  · intro n p hp
    exact chart_product_lower p.program (p.readout 1) (congrFun hp 1)

theorem projectionY_exact :
    (∃ p : TupleProgram 2 1 (Fin 2), p.output = projectionY) ∧
      ∀ (n : ℕ) (p : TupleProgram 2 n (Fin 2)), p.output = projectionY → 1 ≤ n := by
  constructor
  · obtain ⟨p, hp⟩ := chart_product_block
    apply tuple_of_mem_span p
    intro i
    fin_cases i
    · exact hp
    · exact p.input_mem 1
  · intro n p hp
    exact chart_product_lower p.program (p.readout 0) (congrFun hp 0)

theorem pullbackX (target : TupleProgram 2 t ι) :
    ∃ p : TupleProgram 2 (t + 1) ι, p.output = fun i => aeval projectionX (target.output i) := by
  obtain ⟨source, hs⟩ := projectionX_exact.1
  have h := substitute_tuple source.program projectionX
    (fun i => (source.program.mem_span_iff _).mpr ⟨source.readout i, congrFun hs i⟩) target
  rwa [Nat.add_comm] at h

theorem pullbackY (target : TupleProgram 2 t ι) :
    ∃ p : TupleProgram 2 (t + 1) ι, p.output = fun i => aeval projectionY (target.output i) := by
  obtain ⟨source, hs⟩ := projectionY_exact.1
  have h := substitute_tuple source.program projectionY
    (fun i => (source.program.mem_span_iff _).mpr ⟨source.readout i, congrFun hs i⟩) target
  rwa [Nat.add_comm] at h

/-- Equality on the complement of a coordinate hyperplane determines the
polynomial. Multiply by that coordinate before applying evaluation injectivity. -/
theorem polynomial_eq_off_coordinate (j : Fin r) {P Q : Polynomials r}
    (h : ∀ z : Fin r → ℂ, z j ≠ 0 → eval z P = eval z Q) : P = Q := by
  apply mul_left_cancel₀ (X_ne_zero j)
  apply MvPolynomial.funext
  intro z
  simp only [map_mul, eval_X]
  by_cases hz : z j = 0
  · simp [hz]
  · rw [h z hz]

/-- In the affine direction chart [1:u], the common zeros of all polynomials
vanishing on the punctured graph are exactly the incidence equation. -/
theorem graph_closureX (x y u : ℂ) :
    (∀ P : Polynomials 3, (∀ s b : ℂ, s ≠ 0 → eval ![s, s * b, b] P = 0) →
      eval ![x, y, u] P = 0) ↔ x * u = y := by
  constructor
  · intro h
    have he := h (X 0 * X 2 - X 1) (by intro s b _; simp)
    simpa [sub_eq_zero] using he
  · intro h P hP
    let φ : Fin 3 → Polynomials 2 := ![X 0, X 0 * X 1, X 1]
    have he (z : Fin 2 → ℂ) :
        eval z (aeval φ P) = eval ![z 0, z 0 * z 1, z 1] P := by
      rw [eval_substitution]
      have hφ : (fun i => eval z (φ i)) = ![z 0, z 0 * z 1, z 1] := by
        funext i
        fin_cases i <;> simp [φ]
      rw [hφ]
    have hz : aeval φ P = 0 := polynomial_eq_off_coordinate 0 (fun z hne => by
      rw [he, map_zero]
      exact hP (z 0) (z 1) hne)
    rw [← h]
    simpa using (he ![x, u]).symm.trans (by simp [hz])

/-- The corresponding affine closure in the direction chart [v:1]. -/
theorem graph_closureY (x y v : ℂ) :
    (∀ P : Polynomials 3, (∀ b t : ℂ, t ≠ 0 → eval ![b * t, t, b] P = 0) →
      eval ![x, y, v] P = 0) ↔ v * y = x := by
  constructor
  · intro h
    have he := h (X 2 * X 1 - X 0) (by intro b t _; simp)
    simpa [sub_eq_zero] using he
  · intro h P hP
    let φ : Fin 3 → Polynomials 2 := ![X 0 * X 1, X 1, X 0]
    have he (z : Fin 2 → ℂ) :
        eval z (aeval φ P) = eval ![z 0 * z 1, z 1, z 0] P := by
      rw [eval_substitution]
      have hφ : (fun i => eval z (φ i)) = ![z 0 * z 1, z 1, z 0] := by
        funext i
        fin_cases i <;> simp [φ]
      rw [hφ]
    have hz : aeval φ P = 0 := polynomial_eq_off_coordinate 1 (fun z hne => by
      rw [he, map_zero]
      exact hP (z 0) (z 1) hne)
    rw [← h]
    simpa using (he ![v, y]).symm.trans (by simp [hz])

private theorem no_polynomial_division_coordinate (j : Fin r) (N : Polynomials r)
    (z₀ : Fin r → ℂ) (hz : z₀ j = 0) (hN : eval z₀ N ≠ 0) :
    ¬ ∃ P : Polynomials r, ∀ z : Fin r → ℂ, z j ≠ 0 → eval z P = eval z N / z j := by
  rintro ⟨P, hP⟩
  have h : X j * P = N := polynomial_eq_off_coordinate j (fun z hne => by
    rw [map_mul, eval_X, hP z hne, mul_comm, div_mul_cancel₀ _ hne])
  have he := congrArg (fun F : Polynomials r => eval z₀ F) h
  simp [hz, hN.symm] at he

/-- A polynomial chart lift from base coordinates would have to recover
the direction coordinate on the whole chart domain. -/
theorem no_polynomial_chartX_lift :
    ¬ ∃ P : Polynomials 2, ∀ x y : ℂ, x ≠ 0 → eval ![x, y] P = y / x := by
  rintro ⟨P, hP⟩
  apply no_polynomial_division_coordinate 0 (X 1) ![0, 1] (by simp) (by simp)
  refine ⟨P, fun z hz => ?_⟩
  have he : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  simpa only [he, eval_X] using hP (z 0) (z 1) hz

theorem no_polynomial_chartY_lift :
    ¬ ∃ P : Polynomials 2, ∀ x y : ℂ, y ≠ 0 → eval ![x, y] P = x / y := by
  rintro ⟨P, hP⟩
  apply no_polynomial_division_coordinate 1 (X 0) ![1, 0] (by simp) (by simp)
  refine ⟨P, fun z hz => ?_⟩
  have he : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  simpa only [he, eval_X] using hP (z 0) (z 1) hz

/-- Even in the supplied chart inputs, the reciprocal transition coordinate
cannot be a polynomial over the whole overlap. -/
theorem no_polynomial_chart_transition :
    ¬ ∃ P : Polynomials 2, ∀ s u : ℂ, u ≠ 0 → eval ![s, u] P = u⁻¹ := by
  rintro ⟨P, hP⟩
  apply no_polynomial_division_coordinate 1 1 ![0, 0] (by simp) (by simp)
  refine ⟨P, fun z hz => ?_⟩
  have he : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  simpa only [he, map_one, one_div] using hP (z 0) (z 1) hz

end Incidence.PlaneBlowup
