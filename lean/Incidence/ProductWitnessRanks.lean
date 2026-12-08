module

public import Incidence.Algebraic.Deformation.Results.ZeroProduct

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- Identify the single readout with a polynomial by evaluating at the sole index. -/
noncomputable def scalarImage (p : TupleProgram 2 1 Unit) : Submodule ℂ (Polynomials 2) :=
  LinearMap.range ((LinearMap.proj ()).comp (J p))

theorem mem_scalarImage (p : TupleProgram 2 1 Unit) (v : Polynomials 2) :
    v ∈ scalarImage p ↔ (fun _ : Unit => v) ∈ LinearMap.range (J p) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, funext fun i => by cases i; exact hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, congrFun hd ()⟩

theorem scalarImage_zeroZero : scalarImage zeroZero = AffinePlane := by
  ext v
  rw [mem_scalarImage, zeroZero_image]

theorem scalarImage_xZero :
    scalarImage xZero = AffinePlane ⊔ AffinePlane.map (rightMul (X 0)) := by
  ext v
  rw [mem_scalarImage, xZero_image, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b * X 0, ⟨b, hb, rfl⟩, h⟩
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩

private noncomputable def affineMonomials (i : Fin 3) : Polynomials 2 :=
  ![1, X 0, X 1] i

private theorem affinePlane_eq_span :
    AffinePlane = Submodule.span ℂ (Set.range affineMonomials) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact (Program.empty : Program 2 0).one_mem
    · exact (Program.empty : Program 2 0).input_mem 0
    · exact (Program.empty : Program 2 0).input_mem 1

private noncomputable def fiveMonomials (i : Fin 5) : Polynomials 2 :=
  ![1, X 0, X 1, X 0 * X 0, X 0 * X 1] i

private noncomputable def fiveExponents (i : Fin 5) : Fin 2 →₀ ℕ :=
  ![0, Finsupp.single 0 1, Finsupp.single 1 1,
    Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1] i

private theorem fiveExponents_injective : Function.Injective fiveExponents := by
  intro i j h
  have h₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exfalso; simp [fiveExponents] at h₀; done
    | exfalso; simp [fiveExponents] at h₁

private theorem fiveMonomials_independent : LinearIndependent ℂ fiveMonomials := by
  have hm : (fun i => monomial (fiveExponents i) 1 : Fin 5 → Polynomials 2) = fiveMonomials := by
    funext i
    fin_cases i
    · simp [fiveExponents, fiveMonomials]
    · rfl
    · rfl
    · simpa [fiveExponents, fiveMonomials, pow_two] using
        (X_pow_eq_monomial (R := ℂ) (n := (0 : Fin 2)) (e := 2)).symm
    · simp [fiveExponents, fiveMonomials, X]
  rw [← hm]
  simpa only [Function.comp_def, coe_basisMonomials] using
    (basisMonomials (Fin 2) ℂ).linearIndependent.comp fiveExponents fiveExponents_injective

theorem scalarImage_zeroZero_finrank : Module.finrank ℂ (scalarImage zeroZero) = 3 := by
  rw [scalarImage_zeroZero, affinePlane_eq_span]
  have hi : Function.Injective (Fin.castLE (show 3 ≤ 5 by decide)) :=
    fun _ _ h => Fin.ext (congrArg (fun k : Fin 5 => k.val) h)
  have hl : LinearIndependent ℂ affineMonomials := by
    convert fiveMonomials_independent.comp _ hi using 1
    funext i
    fin_cases i <;> rfl
  rw [finrank_span_eq_card hl, Fintype.card_fin]

theorem scalarImage_xZero_finrank : Module.finrank ℂ (scalarImage xZero) = 5 := by
  have he : scalarImage xZero = Submodule.span ℂ (Set.range fiveMonomials) := by
    rw [scalarImage_xZero]
    apply le_antisymm
    · apply sup_le
      · rw [affinePlane_eq_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply Submodule.subset_span
        exact ⟨Fin.castLE (show 3 ≤ 5 by decide) i, by fin_cases i <;> rfl⟩
      · rw [affinePlane_eq_span, Submodule.map_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        apply Submodule.subset_span
        fin_cases i
        · exact ⟨1, by simp [fiveMonomials, affineMonomials, rightMul]⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, by simp [fiveMonomials, affineMonomials, rightMul, mul_comm]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hl : AffinePlane ≤ AffinePlane ⊔ AffinePlane.map (rightMul (X 0)) := le_sup_left
      have hr : AffinePlane.map (rightMul (X 0)) ≤ AffinePlane ⊔ AffinePlane.map (rightMul (X 0)) :=
        le_sup_right
      fin_cases i
      · apply hl
        exact ((Program.empty : Program 2 0).one_mem)
      · apply hl
        exact ((Program.empty : Program 2 0).input_mem 0)
      · apply hl
        exact ((Program.empty : Program 2 0).input_mem 1)
      · apply hr
        exact ⟨X 0, (Program.empty : Program 2 0).input_mem 0, rfl⟩
      · apply hr
        exact ⟨X 1, (Program.empty : Program 2 0).input_mem 1, mul_comm _ _⟩
  rw [he, finrank_span_eq_card fiveMonomials_independent, Fintype.card_fin]

end Incidence.ProductWitnessTangent
