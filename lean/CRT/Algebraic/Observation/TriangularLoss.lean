module

public import CRT.Algebraic.Observation.NullHub

/-!
# Quantitative triangular obstruction

Expand a determinant by rows. A surviving term can draw at most
the available rank from the original matrix. Every remaining row
must come from the error.
-/

@[expose] public section
noncomputable section
namespace Incidence.Triangular
open Finset Matrix
variable {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {ε H : ℝ}

/-- Only strict upper entries have small tolerance. H caps the reverse readings. -/
structure Control (M : Matrix (Fin n) (Fin n) ℂ) (ε H : ℝ) : Prop where
  /-- Diagonal normalization is exact. -/
  diag : ∀ i, M i i = 1
  /-- Prefix error. -/
  upper : ∀ i j, i < j → ‖M i j‖ ≤ ε
  /-- Response on forbidden pairs. -/
  lower : ∀ i j, j < i → ‖M i j‖ ≤ H

/-- Unit lower triangular tables have full rank, including at zero tolerance. -/
theorem exactRank (a : Control M 0 H) : M.rank = n := by
  have h : M.IsLowerTriangular := fun i j e => norm_le_zero_iff.mp (a.upper i j e)
  simpa using Matrix.rank_of_det_ne_zero (show M.det ≠ 0 by rw [M.det_of_isLowerTriangular h]; simp [a.diag])

private theorem countRows (D : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n))
    (nz : D.det ≠ 0) (h : ∀ i ∈ s, D i = M i) : s.card ≤ M.rank := by
  let b : s → Fin n := Subtype.val
  have li : LinearIndependent ℂ (M.submatrix b id).row := by
    have e : (M.submatrix b id).row = D.row ∘ b := funext fun i => (h i i.property).symm
    rw [e]
    exact (Matrix.linearIndependent_rows_of_det_ne_zero nz).comp b Subtype.val_injective
  have r := M.rank_submatrix_le b id
  rwa [li.rank_matrix,Fintype.card_coe] at r

private theorem detBound (D : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (h : ∀ i j, ‖D i j‖ ≤ b i) :
    ‖D.det‖ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∏ i, b i := by
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  suffices ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, D (σ i) i‖ ≤ ∏ i, b i by
    simpa using sum_le_sum (s := univ) (fun i _ => this i)
  intro σ
  have e : ‖∏ i, D (σ i) i‖ ≤ ∏ i, b i := by
    rw [norm_prod,← Equiv.prod_comp σ b]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with z | z <;> simpa [z] using e

/-- Explicit expansion constant, equal to two to the n times n factorial. -/
def cost (n : ℕ) : ℝ :=
  (Fintype.card (Finset (Fin n)) : ℝ) * Fintype.card (Equiv.Perm (Fin n))

/-- Any rank-k approximation of a determinant pays at least n−k
powers of the uniform entry error. -/
theorem perturb (E : Matrix (Fin n) (Fin n) ℂ) (r : M.rank ≤ k) (kn : k ≤ n)
    (p : 0 ≤ ε) (q : ε ≤ H) (m : ∀ i j, ‖M i j‖ ≤ H) (e : ∀ i j, ‖E i j‖ ≤ ε) :
    ‖(M + E).det‖ ≤ cost n * H^k * ε^(n-k) := by
  let D (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ := Matrix.of (s.piecewise M E)
  have eq : (M + E).det = ∑ s, (D s).det :=
    (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_add_univ M E
  have hn := p.trans q
  rw [eq,cost,mul_assoc,mul_assoc]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro s _
  by_cases z : (D s).det = 0
  · rw [z,norm_zero]; positivity
  have l := (countRows (D s) s z (M := M) (by
    intro i hi
    change (s.piecewise M E) i = M i
    simp [Finset.piecewise,hi])).trans r
  apply (detBound (D s) (fun i => if i ∈ s then H else ε) (by
    intro i j
    by_cases a : i ∈ s
    · simpa [D,Finset.piecewise,a] using m i j
    simpa [D,Finset.piecewise,a] using e i j)).trans
  rw [Finset.prod_ite,prod_const,prod_const,filter_mem_eq_inter,univ_inter]
  have a := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ s)
  rw [filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin] at a
  rw [show (univ.filter fun i => i ∉ s).card = k - s.card + (n-k) by omega,
    pow_add,← mul_assoc,← mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p q (k-s.card)) (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc _ (H^s.card),← pow_add,Nat.add_sub_of_le l]; ring

/-- Powered obstruction for all intermediate budgets, valid also for
a zero error. The unit floor absorbs the exact diagonal. -/
theorem obstruction (a : Control M ε H) (r : M.rank ≤ k) (kn : k ≤ n)
    (p : 0 ≤ ε) (q : ε ≤ 1) :
    1 ≤ cost n * max 1 H ^ k * ε ^ (n-k) := by
  let E := Matrix.of fun i j => if i < j then -M i j else 0
  have e (i j) : ‖E i j‖ ≤ ε := by
    by_cases h : i < j
    · simpa [E,h] using a.upper i j h
    simpa [E,h] using p
  have m (i j) : ‖M i j‖ ≤ max 1 H := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((a.upper i j h).trans q).trans (le_max_left _ _)
    · subst j; simp [a.diag]
    exact (a.lower i j h).trans (le_max_right _ _)
  have l : (M + E).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [E,h]
  have b := perturb E r kn p (q.trans (le_max_left _ _)) m e
  rw [Matrix.det_of_isLowerTriangular _ l] at b
  simpa [E,a.diag] using b


/-- Rank one forces exact multiplicative propagation through every pivot. -/
theorem pivot (a : Control M ε H) (r : M.rank ≤ 1) (i j l : Fin n) :
    M i j * M j l = M i l := by
  have z := (ProductWitnessTangent.rank_le_iff_minors_zero M 1).mp r ![i,j] ![j,l]
  rw [Matrix.det_fin_two] at z
  simpa [Matrix.submatrix_apply,a.diag,sub_eq_zero] using z

/-- Exact rank-one reverse bound. -/
theorem corner (a : Control M ε H) (r : M.rank ≤ 1) (hn : 1 < n) (p : 0 ≤ ε) :
    1 ≤ ε^(n-1) * H := by
  let z : Fin n := ⟨0,by omega⟩
  have h (b : ℕ) (hb : b < n) : 1 ≤ ε^b * ‖M ⟨b,hb⟩ z‖ := by
    induction b with
    | zero => simp [show (⟨0,hb⟩ : Fin n) = z from rfl,a.diag]
    | succ b ih =>
      let i : Fin n := ⟨b,by omega⟩
      let j : Fin n := ⟨b+1,hb⟩
      apply (ih i.isLt).trans
      change ε^b * ‖M i z‖ ≤ ε^(b+1) * ‖M j z‖
      rw [← pivot a r i j z,norm_mul,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (a.upper i j (Nat.lt_succ_self b)) (norm_nonneg _)) (by positivity)
  exact (h (n-1) (by omega)).trans (mul_le_mul_of_nonneg_left
    (a.lower _ _ (show 0 < n-1 by omega)) (by positivity))

end Incidence.Triangular
