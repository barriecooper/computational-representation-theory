module

public import CRT.Algebraic.Deformation.Lifting.MinorForms

/-!
# A monomial cover avoiding large coefficient matrices

Leave one coordinate free. Cubes of the others and the products of each
with the square of the free coordinate suffice above a counting threshold.
The proof uses divisibility in the homogeneous piece, without ideal saturation.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Graded
open Module Submodule
open scoped Pointwise
variable {t n k : ℕ} {T : Fin t → Sq n}

/-- A monomial in coefficient coordinates. -/
def term (v : Fin t → ℕ) : Forms t := ∏ i, X i ^ v i

/-- Exponent addition is multiplication. -/
theorem term_add (v w : Fin t → ℕ) : term (v+w) = term v * term w := by
  simp [term,pow_add,Finset.prod_mul_distrib]

/-- A single-coordinate exponent gives a pure power. -/
theorem pure (a : Fin t) (m : ℕ) : term (Pi.single a m) = X a ^ m := by
  unfold term
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private theorem words {f : Forms t} (h : f ∈ Set.range (@X t) ^ k) :
    ∃ v : Fin t → ℕ, ∑ i, v i = k ∧ term v = f := by
  induction k generalizing f with
  | zero =>
    simp at h
    exact ⟨0,by simp,by simp [term,h]⟩
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨g,hg,_,⟨a,rfl⟩,rfl⟩ := h
    obtain ⟨v,ev,rfl⟩ := ih hg
    exact ⟨v+Pi.single a 1,by simp [Finset.sum_add_distrib,ev,Pi.single_apply],
      by rw [term_add,pure,pow_one]⟩

private theorem degree (v : Fin t → ℕ) (s : Finset (Fin t)) :
    ∏ i ∈ s, X i ^ v i ∈ L t ^ (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    exact mul_mem_mul (pow_mem_pow _ (coord i) _) ih

/-- Any known cubic divisor certifies membership at the required degree. -/
theorem divides {v w : Fin t → ℕ} (hv : ∑ i, v i = 3+k) (hw : ∑ i, w i = 3)
    (le : w ≤ v) (hc : term w ∈ cubics T) : term v ∈ relations T k := by
  obtain ⟨u,rfl⟩ := exists_add_of_le le
  simp only [Pi.add_apply,Finset.sum_add_distrib,hw,Nat.add_right_inj] at hv
  rw [term_add,← hv]
  exact mul_mem_mul hc (degree u _)

private theorem cover_one (a : Fin t) (big : 2*t ≤ 3+k)
    (hc : ∀ i, i ≠ a → X i ^ 3 ∈ cubics T)
    (hm : ∀ i, i ≠ a → X a ^ 2 * X i ∈ cubics T)
    (v : Fin t → ℕ) (hv : ∑ i, v i = 3+k) :
    term v ∈ relations T k ∨ term v = X a ^ (3+k) := by
  by_cases h : ∃ i, i ≠ a ∧ 3 ≤ v i
  · obtain ⟨i,ne,e⟩ := h
    left
    apply divides (w := Pi.single i 3) hv (by simp [Pi.single_apply])
    · intro j
      by_cases hj : j = i <;> simp [hj,e]
    · rw [pure]; exact hc i ne
  push Not at h
  have ha : 2 ≤ v a := by
    by_contra! small
    have b : ∑ i, v i < ∑ _ : Fin t, 2 := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : i = a
        · subst i; omega
        · have := h i hi; omega
      · exact ⟨a,Finset.mem_univ _,small⟩
    simp [hv] at b
    omega
  by_cases j : ∃ i, i ≠ a ∧ 1 ≤ v i
  · obtain ⟨i,ne,e⟩ := j
    left
    apply divides (w := Pi.single a 2 + Pi.single i 1) hv
      (by simp [Finset.sum_add_distrib,Pi.single_apply])
    · intro l
      by_cases hl : l = i
      · subst l; simp [ne,e]
      by_cases hs : l = a
      · subst l; simp [Ne.symm ne,ha]
      simp [hl,hs]
    · rw [term_add,pure,pure,pow_one]; exact hm i ne
  push Not at j
  right
  have e : v = Pi.single a (v a) := by
    funext i
    by_cases hi : i = a
    · subst i; simp
    · simp [hi,Nat.lt_one_iff.mp (j i hi)]
  have va : v a = 3+k := by
    conv_lhs at hv => rw [e]
    simpa [Pi.single_apply] using hv
  rw [e,pure,va]

/-- A one-axis cover gives codimension at most one in every degree at
least twice the number of variables. -/
theorem axis (a : Fin t) (big : 2*t ≤ 3+k)
    (hc : ∀ i, i ≠ a → X i ^ 3 ∈ cubics T)
    (hm : ∀ i, i ≠ a → X a ^ 2 * X i ∈ cubics T) : H T k ≤ 1 := by
  let P := span ℂ {X a ^ (3+k)}
  have inc : L t ^ (3+k) ≤ relations T k ⊔ P := by
    rw [L,span_pow]
    apply span_le.mpr
    intro f hf
    obtain ⟨v,hv,rfl⟩ := words hf
    rcases cover_one a big hc hm v hv with e|e
    · exact mem_sup_left e
    · rw [e]; exact mem_sup_right (subset_span (Set.mem_singleton _))
  have m := finrank_mono inc
  have b := finrank_sup_add_finrank_inf_eq (relations T k) P
  have c : finrank ℂ P ≤ 1 := by simpa using finrank_span_le_card (R := ℂ) {X a ^ (3+k)}
  unfold H
  omega

end Incidence.BilinearTensor.Graded
