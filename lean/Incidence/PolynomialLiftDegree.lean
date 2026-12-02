module

public import Incidence.PolynomialLift
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.PolynomialLift

open MvPolynomial
open scoped BigOperators Matrix

variable {ι α : Type*} {m d : ℕ}

theorem totalDegree_pderiv_le (i : ι) (p : Poly ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  have hn : p.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h
    simp [mem_support_iff, coeff_pderiv, h] at hs
  have h := le_totalDegree (mem_support_iff.mpr hn)
  rw [Finsupp.sum_add_index' (h := fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (h := fun _ n => n) rfl] at h
  omega

private theorem degree_add {p q : Poly ι} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ n :=
  (totalDegree_add _ _).trans (max_le hp hq)

private theorem degree_mul {p q : Poly ι} {n k : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ k) :
    (p * q).totalDegree ≤ n + k :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem degree_embed {p : Poly (Base m)} {n : ℕ} (h : p.totalDegree ≤ n) :
    (embed (α := α) p).totalDegree ≤ n :=
  (totalDegree_rename_le _ _).trans h

private theorem degree_det (A : Matrix (Fin m) (Fin m) (Poly ι)) {n : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ n) :
    A.det.totalDegree ≤ m * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Matrix.det_succ_row _ 0]
    apply totalDegree_finsetSum_le
    intro j _
    have hsign : (((-1 : Poly ι) ^ ((0 : Fin (m + 1)) + j : ℕ))).totalDegree ≤ 0 := by
      simpa using totalDegree_pow (-1 : Poly ι) ((0 : Fin (m + 1)) + j)
    have hminor := ih (A.submatrix (0 : Fin (m + 1)).succAbove j.succAbove)
      (fun i k => h _ _)
    have hb := degree_mul (degree_mul hsign (h 0 j)) hminor
    simpa [Nat.succ_mul, Nat.add_comm] using hb

private theorem degree_adjugate (A : Matrix (Fin m) (Fin m) (Poly ι)) {n : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ n) (i j : Fin m) :
    (A.adjugate i j).totalDegree ≤ (m - 1) * n := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsign : ((-1 : Poly ι) ^ (j + i : ℕ)).totalDegree ≤ 0 := by
      simpa using totalDegree_pow (-1 : Poly ι) (j + i : ℕ)
    simpa using degree_mul hsign (degree_det (A.submatrix j.succAbove i.succAbove)
      (fun k l => h (j.succAbove k) (i.succAbove l)))

private theorem degree_mulVec (A : Matrix (Fin m) (Fin m) (Poly ι))
    (v : Fin m → Poly ι) {n k : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ n)
    (hv : ∀ j, (v j).totalDegree ≤ k) (i : Fin m) :
    ((A *ᵥ v) i).totalDegree ≤ n + k :=
  totalDegree_finsetSum_le fun j _ => degree_mul (hA i j) (hv j)

private theorem degree_matrixMul (A B : Matrix (Fin m) (Fin m) (Poly ι))
    {n k : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ n)
    (hB : ∀ i j, (B i j).totalDegree ≤ k) (i j : Fin m) :
    ((A * B) i j).totalDegree ≤ n + k :=
  degree_mulVec A (fun k => B k j) hA (fun k => hB k j) i

variable {F : Residual m}

theorem degree_jacobian (h : ∀ i, (F i).totalDegree ≤ d) (i j : Fin m) :
    (jacobian F i j).totalDegree ≤ d - 1 :=
  (totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (h i) 1)

theorem degree_xPartial (h : ∀ i, (F i).totalDegree ≤ d) (i : Fin m) :
    (xPartial F i).totalDegree ≤ d - 1 :=
  (totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (h i) 1)

theorem degree_determinant (h : ∀ i, (F i).totalDegree ≤ d) :
    (determinant F).totalDegree ≤ m * (d - 1) :=
  degree_det _ (degree_jacobian h)

theorem degree_embeddedAdjugate (h : ∀ i, (F i).totalDegree ≤ d) (i j : Fin m) :
    ((embeddedJacobian (α := α) F).adjugate i j).totalDegree ≤ (m - 1) * (d - 1) :=
  degree_adjugate _ (fun i j => degree_embed (degree_jacobian h i j)) i j

private theorem degree_baseDerivative {V : Fin m → Poly (Base m ⊕ α)}
    {p : Poly (Base m)} {n k : ℕ} (hp : p.totalDegree ≤ n)
    (hV : ∀ j, (V j).totalDegree ≤ k) :
    (baseDerivative V p).totalDegree ≤ k + (n - 1) := by
  have hpartial (i : Base m) :
      (embed (α := α) (pderiv i p)).totalDegree ≤ n - 1 :=
    degree_embed ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hp 1))
  exact degree_add ((hpartial none).trans (Nat.le_add_left _ _))
    (totalDegree_finsetSum_le fun j _ => degree_mul (hV j) (hpartial (some j)))

theorem degree_reciprocalVelocity (h : ∀ i, (F i).totalDegree ≤ d) (i : Fin m) :
    (reciprocalVelocity F i).totalDegree ≤ m * (d - 1) + 1 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have ha : (m - 1) * (d - 1) + (d - 1) = m * (d - 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
  have hV := degree_mulVec (embeddedJacobian (α := Unit) F).adjugate
    (embeddedXPartial F) (degree_embeddedAdjugate h)
    (fun j => degree_embed (degree_xPartial h j)) i
  rw [ha] at hV
  have hR : (-reciprocal m).totalDegree ≤ 1 := by simp [reciprocal]
  simpa [reciprocalVelocity, Pi.smul_apply, smul_eq_mul, Nat.add_comm] using degree_mul hR hV

theorem degree_reciprocalSlope (hm : 0 < m) (hd : 2 ≤ d)
    (h : ∀ i, (F i).totalDegree ≤ d) :
    (reciprocalSlope F).totalDegree ≤ 2 * (m * (d - 1)) := by
  have ha : 0 < m * (d - 1) := Nat.mul_pos hm (by omega)
  have hs := degree_baseDerivative (degree_determinant h) (degree_reciprocalVelocity h)
  change (reciprocalSlope F).totalDegree ≤ _ at hs
  omega

theorem degree_reciprocalField (hm : 0 < m) (hd : 2 ≤ d)
    (h : ∀ i, (F i).totalDegree ≤ d) (j : ReciprocalIndex m) :
    (reciprocalField F j).totalDegree ≤ 2 * (m * (d - 1)) + 2 := by
  rcases j with (_ | i) | _
  · simp [reciprocalField, field]
  · exact (degree_reciprocalVelocity h i).trans (by omega)
  · have hp : (-(reciprocal m ^ 2)).totalDegree ≤ 2 := by
      simp [reciprocal]
    simpa [reciprocalField, field, Nat.add_comm] using
      degree_mul hp (degree_reciprocalSlope hm hd h)

theorem degree_inverseVelocity (hd : 1 ≤ d) (h : ∀ i, (F i).totalDegree ≤ d)
    (i : Fin m) : (inverseVelocity F i).totalDegree ≤ d := by
  have hv := degree_mulVec (inverseMatrix m) (embeddedXPartial F)
    (fun i j => show (inverseMatrix m i j).totalDegree ≤ 1 by simp [inverseMatrix])
    (fun j => degree_embed (degree_xPartial h j)) i
  rw [Nat.add_comm 1, Nat.sub_add_cancel hd] at hv
  simpa [inverseVelocity, Pi.neg_apply, totalDegree_neg] using hv

theorem degree_inverseSlope (hd : 2 ≤ d) (h : ∀ i, (F i).totalDegree ≤ d)
    (i j : Fin m) : (inverseSlope F i j).totalDegree ≤ 2 * d - 2 := by
  have hk := degree_baseDerivative (degree_jacobian h i j)
    (degree_inverseVelocity (by omega) h)
  change (inverseSlope F i j).totalDegree ≤ _ at hk
  omega

theorem degree_inverseField (hd : 2 ≤ d) (h : ∀ i, (F i).totalDegree ≤ d)
    (j : InverseIndex m) : (inverseField F j).totalDegree ≤ 2 * d := by
  rcases j with (_ | i) | ⟨i, j⟩
  · simp [inverseField, field]
  · exact (degree_inverseVelocity (by omega) h i).trans (by omega)
  · have hB (i j : Fin m) : (inverseMatrix m i j).totalDegree ≤ 1 := by
      simp [inverseMatrix]
    have hk := degree_matrixMul _ _ (degree_matrixMul _ _ hB (degree_inverseSlope hd h)) hB i j
    exact (by simpa [inverseField, field] using hk :
      (inverseField F (.inr (i, j))).totalDegree ≤ 1 + (2 * d - 2) + 1).trans (by omega)

private theorem pderiv_eq_zero_of_degree_zero {p : Poly ι} (hp : p.totalDegree = 0) (i : ι) :
    pderiv i p = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp hp, pderiv_C]

private theorem baseDerivative_eq_zero_of_degree_zero
    (V : Fin m → Poly (Base m ⊕ α)) {p : Poly (Base m)} (hp : p.totalDegree = 0) :
    baseDerivative V p = 0 := by
  simp [baseDerivative, pderiv_eq_zero_of_degree_zero hp]

/-- Affine residuals have constant Jacobian determinant, so the reciprocal coordinate is static. -/
theorem reciprocalSlope_eq_zero_of_affine (h : ∀ i, (F i).totalDegree ≤ 1) :
    reciprocalSlope F = 0 := by
  apply baseDerivative_eq_zero_of_degree_zero
  simpa using degree_determinant h

/-- Affine residuals have constant Jacobian entries, so the inverse coordinates are static. -/
theorem inverseSlope_eq_zero_of_affine (h : ∀ i, (F i).totalDegree ≤ 1) :
    inverseSlope F = 0 := by
  funext i j
  apply baseDerivative_eq_zero_of_degree_zero
  simpa using degree_jacobian h i j

theorem degree_reciprocalField_of_affine (h : ∀ i, (F i).totalDegree ≤ 1)
    (j : ReciprocalIndex m) : (reciprocalField F j).totalDegree ≤ 1 := by
  rcases j with (_ | i) | _
  · simp [reciprocalField, field]
  · simpa [reciprocalField, field] using degree_reciprocalVelocity h i
  · simp [reciprocalField, field, reciprocalSlope_eq_zero_of_affine h]

theorem degree_inverseField_of_affine (h : ∀ i, (F i).totalDegree ≤ 1)
    (j : InverseIndex m) : (inverseField F j).totalDegree ≤ 1 := by
  rcases j with (_ | i) | ⟨i, j⟩
  · simp [inverseField, field]
  · exact degree_inverseVelocity le_rfl h i
  · simp [inverseField, field, inverseSlope_eq_zero_of_affine h]

end Incidence.PolynomialLift
