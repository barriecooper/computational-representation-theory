module

public import CRT.Transformations.BlockPolynomialLift
public import CRT.Transformations.PolynomialLiftDegree
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace Incidence.PolynomialLift.Block

open MvPolynomial
open scoped BigOperators Matrix

variable {n : ℕ} {size q : Fin n → ℕ} {pivot : Fin n → Pivot}

noncomputable section

theorem card_ambient (size : Fin n → ℕ) (pivot : Fin n → Pivot) :
    Fintype.card (Ambient size pivot) =
      1 + ∑ i, size i + (∑ i, if pivot i = .reciprocal then 1 else 0) +
        ∑ i, if pivot i = .inverse then size i ^ 2 else 0 := by
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_sigma, Fintype.card_sigma]
  have haux : (∑ i : Fin n, @Fintype.card _ (auxFintype (size := size) (pivot := pivot) i)) =
      (∑ i, if pivot i = .reciprocal then 1 else 0) +
        ∑ i, if pivot i = .inverse then size i ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : pivot i = .reciprocal
    ·
      have he : (match pivot i with
        | .reciprocal => Unit
        | .inverse => Fin (size i) × Fin (size i)) = Unit := by rw [h]
      rw [@Fintype.card_congr _ _ (auxFintype (size := size) (pivot := pivot) i) _ (Equiv.cast he)]
      simp [h]
    · have hi : pivot i = .inverse := by
        cases hp : pivot i <;> simp_all
      have he : (match pivot i with
        | .reciprocal => Unit
        | .inverse => Fin (size i) × Fin (size i)) = (Fin (size i) × Fin (size i)) := by rw [hi]
      rw [@Fintype.card_congr _ _ (auxFintype (size := size) (pivot := pivot) i) _ (Equiv.cast he)]
      simp [hi, pow_two]
  rw [haux]
  simp only [Fintype.card_fin]
  ac_rfl

def weight (size q : Fin n → ℕ) (pivot : Fin n → Pivot) (i : Fin n) : ℕ :=
  match pivot i with
  | .reciprocal => size i * q i + 1
  | .inverse => q i + 1

def bound (S : System size) (q : Fin n → ℕ) (pivot : Fin n → Pivot) (i : Fin n) : ℕ :=
  weight size q pivot i + (S.parents i).attach.sup (fun j => bound S q pivot j.val)
termination_by i.val
decreasing_by exact S.earlier i j.val j.property

theorem bound_eq (S : System size) (q : Fin n → ℕ) (pivot : Fin n → Pivot) (i : Fin n) :
    bound S q pivot i = weight size q pivot i + (S.parents i).sup (bound S q pivot) := by
  rw [bound, Finset.sup_attach]

theorem bound_parent (S : System size) (hj : j ∈ S.parents i) :
    bound S q pivot j ≤ bound S q pivot i := by
  rw [bound_eq S q pivot i]
  exact (Finset.le_sup (f := bound S q pivot) hj).trans (Nat.le_add_left _ _)

variable {S : System size}

private theorem degree_embed {p : Poly (Input size)} {d : ℕ} (h : p.totalDegree ≤ d) :
    (embed (pivot := pivot) p).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans h

private theorem degree_partial {p : Poly (Input size)} {d : ℕ}
    (h : p.totalDegree ≤ d + 1) (j : Input size) : (pderiv j p).totalDegree ≤ d := by
  exact (totalDegree_pderiv_le j p).trans (by omega)

theorem degree_delta (hq : ∀ i a, (S.residual i a).totalDegree ≤ q i + 1) (i : Fin n) :
    (delta S i).totalDegree ≤ size i * q i :=
  degree_det _ fun a _ => degree_partial (hq i a) _

theorem degree_velocity (hq : ∀ i a, (S.residual i a).totalDegree ≤ q i + 1)
    (i : Fin n) (a : Fin (size i)) :
    (velocity S pivot i a).totalDegree ≤ bound S q pivot i := by
  have hf (a : Fin (size i)) : (forcing S pivot i a).totalDegree ≤
      q i + (S.parents i).sup (bound S q pivot) := by
    apply degree_add
    · exact (degree_embed (degree_partial (hq i a) _)).trans (Nat.le_add_right _ _)
    · apply totalDegree_finsetSum_le
      intro j hj
      exact degree_mulVec (J S i j) (velocity S pivot j)
        (fun a _ => degree_embed (degree_partial (hq i a) _))
        (fun b => (degree_velocity hq j b).trans (Finset.le_sup hj)) a
  rw [bound_eq]
  cases hp : pivot i with
  | reciprocal =>
    rw [reciprocal_velocity S i hp]
    have hadj := degree_adjugate (J (pivot := pivot) S i i)
      (fun a _ => degree_embed (degree_partial (hq i a) _))
    have hm : (size i - 1) * q i + q i = size i * q i := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.zero_lt_of_lt a.isLt)]
    have hv := degree_mulVec _ _ hadj hf a
    have hr : (-R (size := size) i hp).totalDegree ≤ 1 := by simp [R]
    have h := degree_mul hr hv
    simp only [Pi.smul_apply, smul_eq_mul, weight, hp]
    exact h.trans (by omega)
  | inverse =>
    rw [inverse_velocity S i hp]
    have hb (a b : Fin (size i)) : (B i hp a b).totalDegree ≤ 1 := by simp [B]
    simpa [Pi.neg_apply, weight, hp, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      degree_mulVec _ _ hb hf a
termination_by i.val
decreasing_by exact S.earlier i j hj

private theorem pderiv_jacobian_outside {i j : Fin n} (hne : j ≠ i)
    (hp : j ∉ S.parents i) (a b : Fin (size i)) (c : Fin (size j)) :
    pderiv (some ⟨j, c⟩) (jacobian S i i a b) = 0 := by
  rw [jacobian, pderiv_comm]
  have hz := congr_fun (congr_fun (jacobian_zero S hne hp) a) c
  change pderiv (some ⟨j, c⟩) (S.residual i a) = 0 at hz
  rw [hz, map_zero]

private theorem pderiv_delta_outside {i j : Fin n} (hne : j ≠ i) (hp : j ∉ S.parents i)
    (c : Fin (size j)) : pderiv (some ⟨j, c⟩) (delta S i) = 0 := by
  classical
  let D := pderiv (R := ℂ) (some (⟨j, c⟩ : Internal size))
  have hp' (f : Fin (size i) → Fin (size i)) (s : Finset (Fin (size i))) :
      D (∏ a ∈ s, jacobian S i i (f a) a) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [Derivation.map_one_eq_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, D.leibniz, ih, pderiv_jacobian_outside hne hp]
      simp
  change D (delta S i) = 0
  rw [delta, Matrix.det_apply', map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [D.leibniz, hp']
  simp [D]

private theorem degree_slope (hq : ∀ i a, (S.residual i a).totalDegree ≤ q i + 1)
    (i : Fin n) {p : Poly (Input size)} {d : ℕ} (hd : p.totalDegree ≤ d)
    (hlocal : ∀ j b, j ≠ i → j ∉ S.parents i → pderiv (some ⟨j, b⟩) p = 0) :
    (slope (velocity S pivot) p).totalDegree ≤ bound S q pivot i + (d - 1) := by
  classical
  have hpartial (j : Input size) : (embed (pivot := pivot) (pderiv j p)).totalDegree ≤ d - 1 :=
    degree_embed ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hd 1))
  unfold slope
  apply degree_add ((hpartial none).trans (Nat.le_add_left _ _))
  apply totalDegree_finsetSum_le
  intro j _
  by_cases hself : j.1 = i
  · rcases j with ⟨j, b⟩
    dsimp at hself
    subst j
    exact degree_mul (degree_velocity hq i b) (hpartial _)
  by_cases hp : j.1 ∈ S.parents i
  · exact degree_mul ((degree_velocity hq j.1 j.2).trans (bound_parent S hp)) (hpartial _)
  · simp [hlocal j.1 j.2 hself hp]

theorem degree_reciprocal_update
    (hq : ∀ i a, (S.residual i a).totalDegree ≤ q i + 1) (i : Fin n)
    (hp : pivot i = .reciprocal) (hd : 0 < (delta S i).totalDegree) :
    (directional (lift S pivot) (R i hp)).totalDegree ≤
      (delta S i).totalDegree + 1 + bound S q pivot i := by
  rw [directional_R]
  have hr : (-(R (size := size) i hp ^ 2)).totalDegree ≤ 2 := by simp [R]
  have hs := degree_slope (pivot := pivot) hq i le_rfl
    (fun _ _ hne hpar => pderiv_delta_outside hne hpar _)
  change (H S pivot i).totalDegree ≤ _ at hs
  exact (degree_mul hr hs).trans (by omega)

theorem degree_inverse_update
    (hq : ∀ i a, (S.residual i a).totalDegree ≤ q i + 1) (i : Fin n)
    (hp : pivot i = .inverse) (hd : 0 < q i) (a b : Fin (size i)) :
    (((B i hp).map (directional (lift S pivot))) a b).totalDegree ≤ q i + 1 + bound S q pivot i := by
  rw [directional_B]
  have hb (a b : Fin (size i)) : (B i hp a b).totalDegree ≤ 1 := by simp [B]
  have hk (a b : Fin (size i)) : (K S pivot i a b).totalDegree ≤ bound S q pivot i + (q i - 1) :=
    degree_slope hq i (degree_partial (hq i a) _) fun _ _ hne hpar =>
      pderiv_jacobian_outside hne hpar a b _
  have h := degree_matrixMul _ _ (degree_matrixMul _ _ hb hk) hb a b
  exact (by simpa using h : ((-(B i hp * K S pivot i * B i hp) :
    Matrix (Fin (size i)) (Fin (size i)) (Poly (Ambient size pivot))) a b).totalDegree ≤ _).trans (by omega)

end

end Incidence.PolynomialLift.Block
