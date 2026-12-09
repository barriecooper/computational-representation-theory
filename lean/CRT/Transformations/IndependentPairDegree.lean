module

public import CRT.Transformations.BlockPolynomialLiftDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Incidence.PolynomialLift.Block.IndependentPairs

noncomputable section

open MvPolynomial
open scoped BigOperators

private theorem degree_aeval_le {ι κ : Type*} (f : ι → Poly κ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : Poly ι) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; arg 2; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  have hp : (m.prod fun i e => f i ^ e).totalDegree ≤ m.sum (fun _ e => e) := by
    unfold Finsupp.prod Finsupp.sum
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
  have h := degree_mul (show (MvPolynomial.C (p.coeff m) : Poly κ).totalDegree ≤ 0 from (totalDegree_C _).le) hp
  exact h.trans (by simpa using le_totalDegree hm)

private theorem degree_mul_exact {ι : Type*} {p t : Poly ι} {a b : ℕ}
    (hp : p.totalDegree = a) (ht : t.totalDegree = b) (ha : 0 < a) (hb : 0 < b) :
    (p * t).totalDegree = a + b := by
  rw [totalDegree_mul_of_isDomain, hp, ht]
  · intro h
    simp [h] at hp
    omega
  · intro h
    simp [h] at ht
    omega

private theorem degree_prod_exact {ι κ : Type*} (f : ι → Poly κ) (s : Finset ι) {d : ℕ}
    (hd : 0 < d) (h : ∀ i ∈ s, (f i).totalDegree = d) :
    (∏ i ∈ s, f i).totalDegree = s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hp := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hx := h i (Finset.mem_insert_self _ _)
    by_cases he : s = ∅
    · simp [he, hx]
    have hs := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    rw [degree_mul_exact hx hp hd (Nat.mul_pos hs hd), Nat.add_mul, Nat.one_mul, Nat.add_comm]

abbrev PairIndex (g : ℕ) := Unit ⊕ (Fin g × Bool)

def r (g : ℕ) : Poly (PairIndex g) := X (.inl ())
def u (i : Fin g) : Poly (PairIndex g) := X (.inr (i, false))
def v (i : Fin g) : Poly (PairIndex g) := X (.inr (i, true))
def pairDelta (i : Fin g) : Poly (PairIndex g) := 1 - MvPolynomial.C (4 : ℂ) * u i * v i

/-- The expanded reciprocal update from the independent-pair calculation. -/
def reciprocalUpdate (g : ℕ) : Poly (PairIndex g) := by
  classical
  exact MvPolynomial.C (4 : ℂ) * r g ^ 3 * ∑ i : Fin g, (v i + MvPolynomial.C (2 : ℂ) * u i ^ 2) *
    ∏ j ∈ Finset.univ.erase i, pairDelta j ^ 2

private theorem degree_scaled {ι : Type*} (a : ℂ) (p : Poly ι) (ha : a ≠ 0) :
    (MvPolynomial.C a * p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  rw [totalDegree_mul_of_isDomain (by simpa using ha) hp, totalDegree_C, zero_add]

private theorem degree_pair_term (i : Fin g) :
    ((v i + MvPolynomial.C (2 : ℂ) * u i ^ 2) * ∏ j ∈ Finset.univ.erase i, pairDelta j ^ 2).totalDegree
      ≤ 2 + (g - 1) * 4 := by
  classical
  have hδ (j : Fin g) : (pairDelta j).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    simp only [totalDegree_one, zero_le, max_eq_right]
    have h := degree_mul (degree_mul
      (show (MvPolynomial.C (4 : ℂ) : Poly (PairIndex g)).totalDegree ≤ 0 from (totalDegree_C _).le) (show (u j).totalDegree ≤ 1 by simp [u]))
      (show (v j).totalDegree ≤ 1 by simp [v])
    exact h
  apply degree_mul
  · have hv : (v i).totalDegree ≤ 2 := by simp [v]
    have hu : (u i ^ 2).totalDegree ≤ 2 := by simp [u]
    exact degree_add hv (degree_mul (show (MvPolynomial.C (2 : ℂ) : Poly (PairIndex g)).totalDegree ≤ 0 from (totalDegree_C _).le) hu)
  · apply (totalDegree_finsetProd _ _).trans
    have h : (∑ j ∈ Finset.univ.erase i, (pairDelta j ^ 2).totalDegree) ≤
        ∑ _j ∈ Finset.univ.erase i, 4 := by
      apply Finset.sum_le_sum
      intro j _
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hδ j))
    exact h.trans_eq (by simp)

theorem degree_reciprocalUpdate {g : ℕ} (hg : 0 < g) :
    (reciprocalUpdate g).totalDegree = 4 * g + 1 := by
  classical
  let i : Fin g := ⟨0, hg⟩
  let t : Poly Unit := X ()
  let f (j : PairIndex g) : Poly Unit := if j = .inr (i, true) then 0 else t
  have hf (j : PairIndex g) : (f j).totalDegree ≤ 1 := by
    by_cases hj : j = .inr (i, true) <;> simp [f, t, hj]
  let e : Poly (PairIndex g) →ₐ[ℂ] Poly Unit := aeval f
  have er : e (r g) = t := by simp [e, r, f]
  have eu (j : Fin g) : e (u j) = t := by simp [e, u, f]
  have ev (j : Fin g) : e (v j) = if j = i then 0 else t := by simp [e, v, f]
  let δ : Poly Unit := 1 - MvPolynomial.C (4 : ℂ) * t * t
  have eδ (j : Fin g) : e (pairDelta j) = if j = i then 1 else δ := by
    by_cases hj : j = i <;> simp [pairDelta, eu, ev, hj, δ]
  have ht : t.totalDegree = 1 := by simp [t]
  have ht2 : (t ^ 2).totalDegree = 2 := by
    rw [pow_two, degree_mul_exact ht ht (by decide) (by decide)]
  have ht3 : (t ^ 3).totalDegree = 3 := by
    rw [pow_succ, degree_mul_exact ht2 ht (by decide) (by decide)]
  have hd : δ.totalDegree = 2 := by
    have h4 : (MvPolynomial.C (4 : ℂ) * t * t).totalDegree = 2 := by
      rw [mul_assoc, ← pow_two]
      change (MvPolynomial.C (4 : ℂ) * t ^ 2).totalDegree = 2
      rw [degree_scaled _ _ (by norm_num), ht2]
    rw [show δ = 1 + -(MvPolynomial.C (4 : ℂ) * t * t) by simp [δ, sub_eq_add_neg]]
    rw [totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_neg, h4]
    simp [totalDegree_neg, h4]
  have hd2 : (δ ^ 2).totalDegree = 4 := by
    rw [pow_two, degree_mul_exact hd hd (by decide) (by decide)]
  let term (j : Fin g) := (e (v j) + MvPolynomial.C (2 : ℂ) * t ^ 2) *
    ∏ k ∈ Finset.univ.erase j, (e (pairDelta k)) ^ 2
  have hspecial : (term i).totalDegree = 2 + (g - 1) * 4 := by
    have hfirst : (MvPolynomial.C (2 : ℂ) * t ^ 2).totalDegree = 2 := by
      rw [degree_scaled _ _ (by norm_num), ht2]
    have hprod : (∏ k ∈ Finset.univ.erase i, (e (pairDelta k)) ^ 2).totalDegree =
        (g - 1) * 4 := by
      simpa using degree_prod_exact (fun k => (e (pairDelta k)) ^ 2)
        (Finset.univ.erase i) (by decide : 0 < 4)
        (fun k hk => by rwa [eδ, ite_eq_right (Finset.ne_of_mem_erase hk)])
    simp only [term, ev, ite_true, zero_add]
    by_cases hg1 : g = 1
    · have he : (Finset.univ.erase i).card = 0 := by simp [hg1]
      simp [Finset.card_eq_zero.mp he, hg1, hfirst]
    · rw [degree_mul_exact hfirst hprod (by decide) (by omega)]
  have hrest : (∑ j ∈ Finset.univ.erase i, term j).totalDegree ≤ 2 + (g - 2) * 4 := by
    apply totalDegree_finsetSum_le
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
    have hprod : (∏ k ∈ Finset.univ.erase j, (e (pairDelta k)) ^ 2).totalDegree ≤
        (g - 2) * 4 := by
      rw [← Finset.insert_erase hij, Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only [eδ i, ite_true, one_pow, one_mul]
      apply (totalDegree_finsetProd _ _).trans
      have h : (∑ k ∈ (Finset.univ.erase j).erase i, (e (pairDelta k) ^ 2).totalDegree) ≤
          ∑ _k ∈ (Finset.univ.erase j).erase i, 4 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [eδ, ite_eq_right (Finset.ne_of_mem_erase hk), hd2]
      exact h.trans_eq (by simp [Finset.card_erase_of_mem hij]; omega)
    exact degree_mul (degree_add (by simp [ev, hji, ht])
      (degree_mul (show (MvPolynomial.C (2 : ℂ) : Poly Unit).totalDegree ≤ 0 from (totalDegree_C _).le) ht2.le)) hprod
  have hsum : (∑ j : Fin g, term j).totalDegree = 2 + (g - 1) * 4 := by
    rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_insert (Finset.notMem_erase _ _)]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, hspecial]
    by_cases hg1 : g = 1
    · have he : (Finset.univ.erase i).card = 0 := by simp [hg1]
      simp [Finset.card_eq_zero.mp he, hspecial]
    · omega
  have he : e (reciprocalUpdate g) = MvPolynomial.C (4 : ℂ) * t ^ 3 * ∑ j : Fin g, term j := by
    simp [reciprocalUpdate, er, eu, term]
  have h4t : (MvPolynomial.C (4 : ℂ) * t ^ 3).totalDegree = 3 := by
    rw [degree_scaled _ _ (by norm_num), ht3]
  apply le_antisymm
  · unfold reciprocalUpdate
    have hr : (MvPolynomial.C (4 : ℂ) * r g ^ 3).totalDegree ≤ 3 := degree_mul (show (MvPolynomial.C (4 : ℂ) : Poly (PairIndex g)).totalDegree ≤ 0 from (totalDegree_C _).le) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 3 (totalDegree_X _).le))
    exact (degree_mul hr (totalDegree_finsetSum_le fun j _ => degree_pair_term j)).trans (by omega)
  · have h := degree_aeval_le f hf (reciprocalUpdate g)
    change (e (reciprocalUpdate g)).totalDegree ≤ _ at h
    rw [he, degree_mul_exact h4t hsum (by decide) (by omega)] at h
    omega

end

end Incidence.PolynomialLift.Block.IndependentPairs
