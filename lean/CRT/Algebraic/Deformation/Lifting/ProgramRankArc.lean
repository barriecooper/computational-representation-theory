module

public import CRT.Algebraic.Deformation.Lifting.EquationTangent
public import CRT.Algebraic.Deformation.RankBlockChart

@[expose] public section

namespace Incidence.ProductWitnessTangent

open MvPolynomial MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms
open Incidence.Linearized.RankBlock

noncomputable section

/-- Apply the same polarization readout coefficientwise in the path
parameter, using four evaluations of the actual arithmetic output. -/
def polarizedArc (g : Polynomial (Polynomials r)) :
    Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
  polarMatrix (fun z => g.map (eval z))

theorem polarizedArc_coeff (g : Polynomial (Polynomials r)) (n : ℕ) (i j : Fin r) :
    (polarizedArc g i j).coeff n = polarization (g.coeff n) i j := by
  simp [polarizedArc, polarMatrix, polarization, Polynomial.coeff_map]

theorem polarizedArc_specialize (f : PolynomialFamily r t ι) (a : ℂ) (k : ι)
    (i j : Fin r) :
    (polarizedArc (f.output k) i j).eval a = polarization ((f.specialize a).output k) i j := by
  simp only [polarizedArc, polarMatrix]
  change Polynomial.evalRingHom a (_ - _ - _ + _) = _
  simp only [map_sub, map_add]
  rw [f.specialize_output]
  simp [polarization, polarMatrix, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]

/-- The linear observation commutes with the actual marked first jet. -/
theorem polarizedArc_marked (f : PolynomialFamily r t ι) {p : TupleProgram r t ι}
    (h : f.BasedAt p) (k : ι) (i j : Fin r) :
    (polarizedArc (f.output k) i j).coeff 1 = polarization (J p f.direction k) i j := by
  rw [polarizedArc_coeff, f.output_coeff_one h]

def squareBase : TupleProgram 2 1 Unit :=
  singleProduct (inputForm 0 0) (inputForm 0 0)

def movingSquareDirection : Direction 2 1 Unit :=
  ⟨stageDirection (inputForm 0 1) (inputForm 0 1), 0⟩

def movingSquare : PolynomialFamily 2 1 Unit := affinePath squareBase movingSquareDirection

theorem movingSquare_output :
    movingSquare.output () =
      (Polynomial.C (X 0 : Polynomials 2) + Polynomial.X * Polynomial.C (X 1)) ^ 2 := by
  unfold movingSquare PolynomialFamily.output
  simp only [evaluateForm_slots, evaluateStages, Fin.cons_zero, Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num [affinePath, squareBase, movingSquareDirection, singleProduct, stageDirection, operands,
    linearPath, registerForm, inputForm, AffineForm.select, constantSlot, inputSlot, registerSlot, Fin.ext_iff, Fin.val_last]
  ring

theorem movingSquare_observation (a : ℂ) :
    polarization ((movingSquare.specialize a).output ()) =
      !![2, 2*a; 2*a, 2*a^2] := by
  classical
  ext i j
  rw [← polarizedArc_specialize]
  fin_cases i <;> fin_cases j <;>
    norm_num [movingSquare_output, polarizedArc, polarMatrix, Pi.single_apply,
      Polynomial.eval_map_apply] <;> ring

theorem movingSquare_observed_jet :
    polarization (J squareBase movingSquareDirection ()) = !![0, 2; 2, 0] := by
  classical
  ext i j
  rw [← show movingSquare.direction = movingSquareDirection from affinePath_direction _ _,
    ← polarizedArc_marked movingSquare (affinePath_based _ _)]
  fin_cases i <;> fin_cases j <;>
    norm_num [movingSquare_output, polarizedArc, polarMatrix, Pi.single_apply, pow_two,
      Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Polynomial.coeff_one]

def scalarBlock (z : ℂ) : ℂ →ₗ[ℂ] ℂ := z • LinearMap.id

/-- The first pivot is the constant 2 in the observed square family. -/
def pivotTwo : ℂ ≃ₗ[ℂ] ℂ :=
  LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) (by norm_num)

theorem movingSquare_rank (a : ℂ) :
    Module.finrank ℂ (assemble (scalarBlock (polarization ((movingSquare.specialize a).output ()) 0 0))
      (scalarBlock (polarization ((movingSquare.specialize a).output ()) 0 1))
      (scalarBlock (polarization ((movingSquare.specialize a).output ()) 1 0))
      (scalarBlock (polarization ((movingSquare.specialize a).output ()) 1 1))).range = 1 := by
  have hp : pivotTwo.toLinearMap = scalarBlock 2 := by
    apply LinearMap.ext
    intro x
    rfl
  rw [movingSquare_observation]
  have h₀₀ : (!![2, 2*a; 2*a, 2*a^2] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 2 := rfl
  have h₀₁ : (!![2, 2*a; 2*a, 2*a^2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 2*a := rfl
  have h₁₀ : (!![2, 2*a; 2*a, 2*a^2] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 2*a := rfl
  have h₁₁ : (!![2, 2*a; 2*a, 2*a^2] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 2*a^2 := rfl
  rw [h₀₀, h₀₁, h₁₀, h₁₁, ← hp]
  have hdim : Module.finrank ℂ ℂ = 1 := Module.finrank_self _
  apply (show Module.finrank ℂ _ = Module.finrank ℂ ℂ → _ from fun h => h.trans hdim)
  rw [pivot_rank_iff]
  apply LinearMap.ext
  intro x
  change 2*a^2*x = (2*a) * ((2 : ℂ)⁻¹ * ((2*a)*x))
  ring

/-- The ambient affine line along the marked first jet requires the
quadratic correction to stay at rank one. -/
theorem movingSquare_uncorrected_rank (a : ℂ) (ha : a ≠ 0) :
    Module.finrank ℂ (assemble pivotTwo.toLinearMap (scalarBlock (2*a))
      (scalarBlock (2*a)) 0).range ≠ 1 := by
  intro h
  have hdim : Module.finrank ℂ ℂ = 1 := Module.finrank_self _
  have h' := (pivot_rank_iff pivotTwo _ _ _).mp (h.trans hdim.symm)
  have he := LinearMap.congr_fun h' 1
  change (0 : ℂ) = (2*a) * ((2 : ℂ)⁻¹ * ((2*a)*1)) at he
  have hz : a*a = 0 := by linear_combination -he/2
  exact ha ((mul_eq_zero.mp hz).elim id id)

private theorem eval_slots (f : AffineForm r t) (v : Fin t → Polynomials r) (x : Fin r → ℂ) :
    eval x (f.eval v) = f (constantSlot r t) + ∑ j, f (inputSlot t j) * x j +
      ∑ j, f (registerSlot j) * eval x (v j) := by
  rw [← evaluateForm_baseline, evaluateForm_map]
  simpa only [Function.comp_def, eval_X, eval_C] using
    evaluateForm_slots x f (fun j => eval x (v j))

/-- Even with arbitrary marked changes to all operand and readout slots,
the output differential at the square has no complementary normal entry. -/
theorem squareBase_marked_normal_zero (d : Direction 2 1 Unit) :
    polarization (J squareBase d ()) 1 1 = 0 := by
  unfold squareBase
  rw [singleProduct_J]
  have he (x : Fin 2 → ℂ) (hx : x 0 = 0) :
      eval x ((Program.empty.push (inputForm 0 0) (inputForm 0 0)).output (d.2 ()) +
        (AffineForm.eval (d.1 0).1 Program.empty.registers * (inputForm 0 0).eval Program.empty.registers +
          AffineForm.eval (d.1 0).2 Program.empty.registers * (inputForm 0 0).eval Program.empty.registers)) =
        d.2 () (constantSlot 2 1) + d.2 () (inputSlot 1 1) * x 1 := by
    simp only [map_add, map_mul, inputForm, AffineForm.eval_select, basis, constantSlot,
      inputSlot, Fin.addCases_right, Fin.addCases_left, eval_X, hx, mul_zero, add_zero]
    change eval x ((d.2 ()).eval (Program.empty.push (inputForm 0 0) (inputForm 0 0)).registers) = _
    rw [eval_slots]
    simp [Fin.sum_univ_two, Program.registers, hx, constantSlot, inputSlot]
  change polarMatrix (fun x => eval x _) 1 1 = 0
  simp only [polarMatrix]
  rw [he _ (by simp), he _ (by simp),
    he _ (by simp)]
  simp
  ring

/-- At a diagonal rank-one base, the complementary first coefficient
vanishes for a polynomial rank-preserving arc even if its pivot varies. -/
theorem rankOne_polynomial_normal_zero (a b c d : Polynomial ℂ)
    (ha : a.coeff 0 ≠ 0) (hb : b.coeff 0 = 0) (hc : c.coeff 0 = 0) (hd : d.coeff 0 = 0)
    (h : ∀ z : ℂ, (!![a.eval z, b.eval z; c.eval z, d.eval z]).rank ≤ 1) :
    d.coeff 1 = 0 := by
  have hf : a*d = b*c := Polynomial.funext fun z => by
    have he := (rank_le_iff_minors_zero _ _).mp (h z) id id
    rw [Matrix.submatrix_id_id, Matrix.det_fin_two_of] at he
    simpa using sub_eq_zero.mp he
  have he := congrArg (fun f : Polynomial ℂ => f.coeff 1) hf
  simp only [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.mem_singleton, Prod.mk.injEq, Nat.zero_ne_one, false_and, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, hb, hc, hd, zero_mul, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left ha

/-- At diag(2,0), the kernel-to-cokernel normal of a symmetric
direction is the restriction to the complementary coordinate. -/
def squareNormal : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun H := H 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem squareNormal_surjective_iff (P : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Function.Surjective (squareNormal.comp P.subtype) ↔ ∃ H ∈ P, H 1 1 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨H,hH⟩ := h 1
    change H.val 1 1 = 1 at hH
    exact ⟨H.val,H.property,fun hz => one_ne_zero (hH.symm.trans hz)⟩
  · rintro ⟨H,hH,hn⟩ y
    refine ⟨⟨(y / H 1 1) • H,P.smul_mem _ hH⟩, ?_⟩
    change y / H 1 1 * H 1 1 = y
    exact div_mul_cancel₀ y hn

/-- Two symmetric pattern directions distinguish a transverse pattern
from the off-diagonal marked direction of the actual square arc. -/
theorem squareNormal_pattern_controls :
    Function.Surjective (squareNormal.comp
      (Submodule.span ℂ {Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)}).subtype) ∧
    ¬ Function.Surjective (squareNormal.comp
      (Submodule.span ℂ {!![0, (2 : ℂ); 2, 0]}).subtype) := by
  constructor
  · apply (squareNormal_surjective_iff _).mpr
    exact ⟨_, Submodule.subset_span (Set.mem_singleton _), by simp⟩
  · rw [squareNormal_surjective_iff]
    rintro ⟨H,hH,hn⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hH
    exact hn (by simp)

theorem squareNormal_excluded :
    ¬ ∃ d : Direction 2 1 Unit,
      polarization (J squareBase d ()) = Matrix.single 1 1 1 := by
  rintro ⟨d,hd⟩
  have h := congrFun (congrFun hd 1) 1
  change polarization (J squareBase d ()) 1 1 = _ at h
  rw [squareBase_marked_normal_zero] at h
  norm_num at h

end

end Incidence.ProductWitnessTangent
