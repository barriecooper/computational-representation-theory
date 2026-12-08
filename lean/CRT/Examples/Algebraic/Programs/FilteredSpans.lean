module

public import CRT.Algebraic.Programs.FilteredSpans

@[expose] public section

namespace Incidence.FilteredProductSpans

open MvPolynomial Set
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- Two examples use the same affine seed and different one-product stages. -/
noncomputable def squareProgram (i : Fin 2) : Program 2 1 :=
  Program.empty.push (AffineForm.select (Fin.natAdd 1 (Fin.castAdd 0 i))) (AffineForm.select (Fin.natAdd 1 (Fin.castAdd 0 i)))

noncomputable def squareSpan (i : Fin 2) : Submodule ℂ (Polynomials 2) :=
  (squareProgram i).span

theorem affine_le_squareSpan (i : Fin 2) :
    (Program.empty : Program 2 0).span ≤ squareSpan i :=
  Program.span_push _ _ _

theorem square_mem (i : Fin 2) : X i ^ 2 ∈ squareSpan i := by
  let p : Program 2 0 := Program.empty
  let f : AffineForm 2 0 := AffineForm.select (Fin.natAdd 1 (Fin.castAdd 0 i))
  have hf : p.output f = X i := by
    unfold Program.output f
    rw [AffineForm.eval_select, basis, Fin.addCases_right, Fin.addCases_left]
  change X i ^ 2 ∈ (p.push f f).span
  rw [pow_two, ← hf]
  exact p.product_mem f f

theorem square_attainable (i : Fin 2) : Attainable 2 1 (squareSpan i) :=
  ⟨1, le_rfl, squareProgram i, le_rfl⟩

private theorem rank_of_monomials {ι : Type} [Fintype ι]
    {W : Submodule ℂ (Polynomials 2)} [Module.Finite ℂ W]
    (m : ι → (Fin 2 →₀ ℕ)) (hm : Function.Injective m)
    (h : ∀ i, monomial (m i) 1 ∈ W) : Fintype.card ι ≤ Module.finrank ℂ W := by
  have hl : LinearIndependent ℂ (fun i => monomial (m i) 1 : ι → Polynomials 2) := by
    simpa only [Function.comp_def, coe_basisMonomials] using
      (basisMonomials (Fin 2) ℂ).linearIndependent.comp m hm
  let u (i : ι) : W := ⟨monomial (m i) 1, h i⟩
  have hu : LinearIndependent ℂ u := hl.of_comp W.subtype
  exact hu.fintype_card_le_finrank

private noncomputable def affineExponents : Fin 3 → Fin 2 →₀ ℕ :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1]

private theorem affineExponents_injective : Function.Injective affineExponents := by
  intro i j h
  have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exfalso; simp [affineExponents] at h₀; done
    | exfalso; simp [affineExponents] at h₁

private theorem affineExponents_degree (i : Fin 3) : (affineExponents i).degree ≤ 1 := by
  fin_cases i <;> simp [affineExponents, Finsupp.degree_single]

private theorem affineMonomial_mem (i : Fin 3) :
    monomial (affineExponents i) 1 ∈ (Program.empty : Program 2 0).span := by
  fin_cases i
  · exact (Program.empty : Program 2 0).one_mem
  · exact Program.empty.input_mem 0
  · exact Program.empty.input_mem 1

private noncomputable def squareExponents (i : Fin 2) (j : Fin 4) : Fin 2 →₀ ℕ :=
  Fin.lastCases (Finsupp.single i 2) affineExponents j

private theorem squareExponents_injective (i : Fin 2) : Function.Injective (squareExponents i) := by
  have hm (j : Fin 3) : squareExponents i j.castSucc = affineExponents j := by
    simp [squareExponents]
  have hl : squareExponents i (Fin.last 3) = Finsupp.single i 2 := by
    simp only [squareExponents, Fin.lastCases_last]
  have hne (j : Fin 3) : squareExponents i (Fin.last 3) ≠ squareExponents i j.castSucc := by
    intro h
    rw [hl, hm] at h
    have hd := affineExponents_degree j
    rw [← h, Finsupp.degree_single] at hd
    omega
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro k
    refine Fin.lastCases (fun _ => rfl) (fun k h => (hne k h).elim) k
  · intro k
    refine Fin.lastCases (fun h => (hne j h.symm).elim) (fun k h => ?_) k
    rw [hm, hm] at h
    exact congrArg Fin.castSucc (affineExponents_injective h)

private theorem affine_finrank_ge :
    3 ≤ Module.finrank ℂ (Program.empty : Program 2 0).span := by
  let _ := attainable_finite (affine_attainable 2 0)
  simpa only [Fintype.card_fin] using
    rank_of_monomials affineExponents affineExponents_injective affineMonomial_mem

theorem square_finrank_ge (i : Fin 2) : 4 ≤ Module.finrank ℂ (squareSpan i) := by
  let _ := attainable_finite (square_attainable i)
  have h (j : Fin 4) : monomial (squareExponents i j) 1 ∈ squareSpan i := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [squareExponents, Fin.lastCases_last, ← X_pow_eq_monomial] using square_mem i
    · simpa [squareExponents] using affine_le_squareSpan i (affineMonomial_mem j)
  simpa only [Fintype.card_fin] using
    rank_of_monomials (squareExponents i) (squareExponents_injective i) h

theorem square_maximal (i : Fin 2) {W : Submodule ℂ (Polynomials 2)}
    (h : squareSpan i ≤ W) (ha : Attainable 2 1 W) : W = squareSpan i := by
  let _ := attainable_finite ha
  exact (Submodule.eq_of_le_of_finrank_le h ((attainable_finrank ha).trans (square_finrank_ge i))).symm

private theorem squares_independent :
    LinearIndependent ℂ (fun i : Fin 2 => X i ^ 2 : Fin 2 → Polynomials 2) := by
  have hinj : Function.Injective (fun i : Fin 2 => Finsupp.single i (2 : ℕ)) := by
    intro i j h
    by_contra hne
    have he := congrArg (fun e : Fin 2 →₀ ℕ => e i) h
    simp [hne] at he
  simpa only [Function.comp_def, coe_basisMonomials, ← X_pow_eq_monomial] using
    (basisMonomials (Fin 2) ℂ).linearIndependent.comp _ hinj

theorem square_common_upper_lower {W : Submodule ℂ (Polynomials 2)}
    (hx : squareSpan 0 ≤ W) (hy : squareSpan 1 ≤ W) (ha : Attainable 2 b W) : 2 ≤ b := by
  obtain ⟨t, ht, p, hp⟩ := ha
  obtain ⟨q, hq⟩ := tuple_of_mem_span p (fun i : Fin 2 => X i ^ 2) (fun i => by
    fin_cases i
    · exact hp (hx (square_mem 0))
    · exact hp (hy (square_mem 1)))
  have hd (i : Fin 2) : (q.output i).IsHomogeneous 2 := by
    rw [hq]
    simpa using (isHomogeneous_X ℂ i).pow 2
  have hc := card_le_products_of_independent_quadratics q hd (hq ▸ squares_independent)
  exact (by simpa using hc : 2 ≤ t).trans ht

theorem square_join_exact :
    Attainable 2 2 (squareSpan 0 ⊔ squareSpan 1) ∧
    ∀ b, Attainable 2 b (squareSpan 0 ⊔ squareSpan 1) → 2 ≤ b :=
  ⟨attainable_sup (square_attainable 0) (square_attainable 1),
    fun _ => square_common_upper_lower le_sup_left le_sup_right⟩

theorem square_no_budget_one_upper :
    ¬ ∃ W, squareSpan 0 ≤ W ∧ squareSpan 1 ≤ W ∧ Attainable 2 1 W := by
  rintro ⟨W, hx, hy, ha⟩
  have h := square_common_upper_lower hx hy ha
  omega

theorem square_incomparable : ¬ squareSpan 0 ≤ squareSpan 1 ∧ ¬ squareSpan 1 ≤ squareSpan 0 :=
  ⟨fun h => square_no_budget_one_upper ⟨_, h, le_rfl, square_attainable 1⟩,
    fun h => square_no_budget_one_upper ⟨_, le_rfl, h, square_attainable 0⟩⟩

/-- The full three-dimensional semantic overlap does not lower the
two-product join cost. -/
theorem square_overlap : squareSpan 0 ⊓ squareSpan 1 = (Program.empty : Program 2 0).span := by
  let A := (Program.empty : Program 2 0).span
  let I := squareSpan 0 ⊓ squareSpan 1
  have hAI : A ≤ I := le_inf (affine_le_squareSpan 0) (affine_le_squareSpan 1)
  let _ := attainable_finite (attainable_of_le (inf_le_left : I ≤ squareSpan 0) (square_attainable 0))
  apply le_antisymm _ hAI
  by_contra hIA
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hAI hIA)
  have h₄ : 4 ≤ Module.finrank ℂ I := affine_finrank_ge.trans_lt hlt
  let _ := attainable_finite (square_attainable 0)
  have he : I = squareSpan 0 := Submodule.eq_of_le_of_finrank_le inf_le_left
    ((attainable_finrank (square_attainable 0)).trans h₄)
  exact square_incomparable.1 (he ▸ (inf_le_right : I ≤ squareSpan 1))

end Incidence.FilteredProductSpans
