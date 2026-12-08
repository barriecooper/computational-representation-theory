module

public import CRT.Algebraic.Geometry.GradedChartSupport
import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace Incidence.GradedChartSupport

open MvPolynomial Set
open MELMultivariateFiltration WeightedChart
open scoped BigOperators

def Compatible (n : ℕ) (F G : Polynomials 2) : Prop :=
  ∀ a b : ℂ, b ≠ 0 → eval ![a, b] F = eval ![a * b ^ n, b⁻¹] G

noncomputable def directionRow (F : Polynomials 2) (j : ℕ) : Polynomial ℂ :=
  uniqueAlgEquiv ℂ (Fin 1) (transverseCoefficient j F)

private theorem eval_directionRow (F : Polynomials 2) (j : ℕ) (b : ℂ) :
    (directionRow F j).eval b = eval (fun _ => b) (transverseCoefficient j F) := by
  exact eval₂_uniqueAlgEquiv (σ := Fin 1) (f := transverseCoefficient j F)
    (φ := RingHom.id ℂ) (a := fun _ => b)

private theorem reciprocal_degree {F G : Polynomial ℂ} (N : ℕ)
    (h : ∀ b : ℂ, b ≠ 0 → F.eval b = b ^ N * G.eval b⁻¹) : F.natDegree ≤ N := by
  by_cases hF : F = 0
  · simp [hF]
  let M := max N G.natDegree
  have hNM : N ≤ M := le_max_left ..
  have hGM : G.natDegree ≤ M := le_max_right ..
  have hpoint (b : ℂ) (hb : b ≠ 0) :
      (Polynomial.X ^ (M - N) * F).eval b = (G.reflect M).eval b := by
    let _ := invertibleOfNonzero (inv_ne_zero hb)
    have hr := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) b⁻¹ M G hGM
    have hrev : (G.reflect M).eval b * (b⁻¹) ^ M = G.eval b⁻¹ := by
      simpa [invOf_eq_inv] using hr
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, h b hb, ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel hNM, ← hrev]
    calc
      _ = (G.reflect M).eval b * (b ^ M * (b⁻¹) ^ M) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one]
  have he : Polynomial.X ^ (M - N) * F = G.reflect M := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)
    apply Polynomial.funext
    intro b
    by_cases hb : b = 0
    · simp [hb]
    · simpa only [Polynomial.eval_mul, Polynomial.eval_X] using
        congrArg (fun z => b * z) (hpoint b hb)
  have hdeg := Polynomial.natDegree_reflect_le (N := M) (p := G)
  rw [max_eq_left hGM, ← he, Polynomial.natDegree_X_pow_mul _ hF] at hdeg
  omega

theorem compatible_row_degree {n : ℕ} {F G : Polynomials 2} (h : Compatible n F G) (j : ℕ) :
    (directionRow F j).natDegree ≤ n * j := by
  apply reciprocal_degree (n * j)
  intro b hb
  rw [eval_directionRow, eval_directionRow, pow_mul]
  exact coefficient_on_overlap n j h hb

private theorem row_coefficient (F : Polynomials 2) (j i : ℕ) :
    (directionRow F j).coeff i = F.coeff (exponent j i) := by
  rw [directionRow, coeff_uniqueAlgEquiv]
  change ((finSuccEquiv ℂ 1 F).coeff j).coeff (Finsupp.single (0 : Fin 1) i) = _
  rw [finSuccEquiv_coeff_coeff]
  congr 1
  ext k
  fin_cases k
  · simp [exponent]
  · change (Finsupp.cons j (Finsupp.single (0 : Fin 1) i)) (Fin.succ (0 : Fin 1)) = _
    rw [Finsupp.cons_succ]
    simp [exponent]

private theorem exponent_eta (e : Fin 2 →₀ ℕ) : exponent (e 0) (e 1) = e := by
  ext i
  fin_cases i
  · simp [exponent]
  · simp [exponent]

private theorem mem_of_rows {F : Polynomials 2} {n D : ℕ}
    (hD : (finSuccEquiv ℂ 1 F).natDegree ≤ D)
    (hrow : ∀ j, (directionRow F j).natDegree ≤ n * j) :
    F ∈ chartSpan n D := by
  classical
  nth_rw 1 [F.as_sum]
  apply Submodule.sum_mem
  intro e he
  have hc := mem_support_iff.mp he
  have hcoef : (directionRow F (e 0)).coeff (e 1) ≠ 0 := by
    rwa [row_coefficient, exponent_eta]
  have h₁ : e 0 ≤ D := by
    apply Nat.le_trans _ hD
    apply Polynomial.le_natDegree_of_ne_zero
    intro hz
    apply hcoef
    rw [directionRow]
    change (uniqueAlgEquiv ℂ (Fin 1) ((finSuccEquiv ℂ 1 F).coeff (e 0))).coeff (e 1) = 0
    rw [hz, map_zero, Polynomial.coeff_zero]
  have h₂ : e 1 ≤ n * e 0 := (Polynomial.le_natDegree_of_ne_zero hcoef).trans (hrow _)
  let a : Index n D := ⟨⟨e 0, Nat.lt_succ_of_le h₁⟩, ⟨e 1, Nat.lt_succ_of_le h₂⟩⟩
  have ha : chartMonomial n D a ∈ chartSpan n D := Submodule.subset_span (mem_range_self a)
  have hh := (chartSpan n D).smul_mem (F.coeff e) ha
  change F.coeff e • monomial (exponent (e 0) (e 1)) 1 ∈ _ at hh
  simpa [exponent_eta, smul_monomial] using hh

private theorem monomial_overlap (n j i : ℕ) (hi : i ≤ n * j) :
    Compatible n (monomial (exponent j i) 1) (monomial (exponent j (n * j - i)) 1) := by
  intro a b hb
  have he (k l : ℕ) :
      (monomial (exponent k l) (1 : ℂ) : Polynomials 2) = X 0 ^ k * X 1 ^ l := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, exponent]
  simp only [he, map_mul, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, ← pow_mul]
  have hsplit : n * j = i + (n * j - i) := by omega
  have hpow := congrArg (fun k : ℕ => b ^ k) hsplit
  rw [pow_add] at hpow
  rw [hpow, ← mul_assoc, mul_assoc (a ^ j * b ^ i), ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, mul_one]

private noncomputable def compatibleSpan (n : ℕ) : Submodule ℂ (Polynomials 2) where
  carrier := {F | ∃ G, Compatible n F G}
  zero_mem' := ⟨0, fun a b _ => by simp⟩
  add_mem' := by
    rintro F H ⟨G, hG⟩ ⟨K, hK⟩
    exact ⟨G + K, fun a b hb => by rw [map_add, map_add, hG a b hb, hK a b hb]⟩
  smul_mem' := by
    rintro c F ⟨G, hG⟩
    exact ⟨c • G, fun a b hb => by simp only [smul_eq_C_mul, map_mul, eval_C, hG a b hb]⟩

theorem compatible_of_mem {F : Polynomials 2} {n D : ℕ} (h : F ∈ chartSpan n D) :
    ∃ G, Compatible n F G := by
  have hs : chartSpan n D ≤ compatibleSpan n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact ⟨_, monomial_overlap n j.val i.val (Nat.le_of_lt_succ i.isLt)⟩
  exact hs h

theorem compatible_iff_rows (n : ℕ) (F : Polynomials 2) :
    (∃ G, Compatible n F G) ↔ ∀ j, (directionRow F j).natDegree ≤ n * j := by
  refine ⟨fun ⟨_, h⟩ j => compatible_row_degree h j, fun h => ?_⟩
  exact compatible_of_mem (mem_of_rows (D := (finSuccEquiv ℂ 1 F).natDegree) le_rfl h)

theorem compatible_unique {F G H : Polynomials 2} {n : ℕ}
    (hG : Compatible n F G) (hH : Compatible n F H) : G = H := by
  apply PlaneBlowup.polynomial_eq_off_coordinate 1
  intro z hz
  have h := (hG (z 0 * z 1 ^ n) (z 1)⁻¹ (inv_ne_zero hz)).symm.trans
    (hH (z 0 * z 1 ^ n) (z 1)⁻¹ (inv_ne_zero hz))
  rw [inv_inv, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one] at h
  have he : ![z 0, z 1] = z := by funext i; fin_cases i <;> rfl
  rwa [he] at h

private theorem chartSpan_degree {F : Polynomials 2} {n D : ℕ} (h : F ∈ chartSpan n D) :
    (finSuccEquiv ℂ 1 F).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hs : chartSpan n D ≤ LinearMap.ker (transverseCoefficient j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, l⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (uniqueAlgEquiv ℂ (Fin 1)).injective
    rw [map_zero]
    change directionRow (chartMonomial n D ⟨k, l⟩) j = 0
    ext i
    rw [row_coefficient, chartMonomial, coeff_monomial, Polynomial.coeff_zero, ite_eq_right]
    intro he
    have hjk : k.val = j := by simpa [exponent] using congrArg (fun e => e 0) he
    have hk := k.isLt
    omega
  exact LinearMap.mem_ker.mp (hs h)

/-- The monomial span is exactly the space of compatible polynomial
readouts through transverse degree D. -/
theorem mem_chartSpan_iff {F : Polynomials 2} {n D : ℕ} :
    F ∈ chartSpan n D ↔
      (finSuccEquiv ℂ 1 F).natDegree ≤ D ∧ ∃ G, Compatible n F G := by
  refine ⟨fun h => ⟨chartSpan_degree h, compatible_of_mem h⟩, ?_⟩
  rintro ⟨hd, G, hg⟩
  exact mem_of_rows hd (compatible_row_degree hg)

theorem chartSpan_mul {F G : Polynomials 2} {n D E : ℕ}
    (hF : F ∈ chartSpan n D) (hG : G ∈ chartSpan n E) :
    F * G ∈ chartSpan n (D + E) := by
  obtain ⟨hf, F', hf'⟩ := mem_chartSpan_iff.mp hF
  obtain ⟨hg, G', hg'⟩ := mem_chartSpan_iff.mp hG
  refine mem_chartSpan_iff.mpr ⟨?_, F' * G', ?_⟩
  · rw [map_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)
  · intro a b hb
    rw [map_mul, map_mul, hf' a b hb, hg' a b hb]

/-- Reversal is padded in the prescribed weight n*j, including when the
input direction row has smaller degree. -/
theorem compatible_row_reflect {n : ℕ} {F G : Polynomials 2} (h : Compatible n F G) (j : ℕ) :
    directionRow G j = (directionRow F j).reflect (n * j) := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)
  apply Polynomial.funext
  intro b
  simp only [Polynomial.eval_mul, Polynomial.eval_X]
  by_cases hb : b = 0
  · simp [hb]
  · congr 1
    have he := coefficient_on_overlap n j h (inv_ne_zero hb)
    rw [inv_inv, ← pow_mul, ← eval_directionRow, ← eval_directionRow] at he
    let _ := invertibleOfNonzero (inv_ne_zero hb)
    have hr := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) b⁻¹ (n * j)
      (directionRow F j) (compatible_row_degree h j)
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, he] at hr
    exact (mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hb)) (hr.trans (mul_comm _ _))).symm

end Incidence.GradedChartSupport
