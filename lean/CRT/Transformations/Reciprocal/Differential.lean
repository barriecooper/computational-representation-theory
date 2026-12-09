module

public import CRT.Transformations.Reciprocal.Residual
public import CRT.Transformations.PresentationContraction
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace Incidence.ReciprocalPartition

open Matrix TrivSqZeroExt
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The differential relative to the fixed clock. -/
def pairDifferential (u v du dv : R) : R × R :=
  (du - 2 * v * dv, dv - 2 * u * du)

def determinantDifferential (u v du dv : R) : R := -(4 * (du * v + u * dv))

def dual (x dx : R) : DualNumber R := TrivSqZeroExt.inl x + TrivSqZeroExt.inr dx

theorem dual_pairRows (x u v du dv : R) :
    let y := pairRows (dual x 0) (dual u du) (dual v dv)
    (TrivSqZeroExt.snd y.1, TrivSqZeroExt.snd y.2) = pairDifferential u v du dv := by
  simp [pairRows, pairDifferential, pow_two, dual]
  constructor <;> ring

theorem dual_determinant (u v du dv : R) :
    TrivSqZeroExt.snd (determinant (dual u du) (dual v dv)) =
      determinantDifferential u v du dv := by
  unfold determinant
  rw [show (4 : DualNumber R) = 1 + 1 + 1 + 1 by norm_num]
  simp [determinantDifferential, dual]
  ring

variable {I : Type*} [DecidableEq I]

/-- Directional product rule, including zero or nonunit inputs. -/
theorem dual_product (A : Finset I) (d w : I → R) :
    TrivSqZeroExt.snd (product A (fun i => dual (d i) (w i))) =
      ∑ i ∈ A, complement A d i * w i := by
  have fstProd (B : Finset I) :
      TrivSqZeroExt.fst (product B (fun i => dual (d i) (w i))) = product B d := by
    change (TrivSqZeroExt.fstHom R R R) (∏ i ∈ B, dual (d i) (w i)) = _
    rw [map_prod]
    simp [dual, product]
  induction A using Finset.induction_on with
  | empty => simp [product]
  | insert i A hi ih =>
    have hp : product (insert i A) (fun k => dual (d k) (w k)) =
        dual (d i) (w i) * product A (fun k => dual (d k) (w k)) :=
      Finset.prod_insert hi
    rw [hp, DualNumber.snd_mul, fstProd, ih, Finset.sum_insert hi, Finset.mul_sum]
    simp only [dual, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
    rw [show complement (insert i A) d i = product A d by simp [complement, hi], add_comm, mul_comm (w i) (product A d)]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hki : i ≠ k := fun h => hi (h.symm ▸ hk)
    simp only [complement, Finset.erase_insert_of_ne hki, product,
      Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
    ring

omit [DecidableEq I] in
/-- The corrected forward lift satisfies the group graph equation over dual
numbers for arbitrary ambient input velocities at a consistent point. -/
theorem correctedForward_dual_graph (A : Finset I) (d dd r dr : I → R)
    (hr : ∀ i ∈ A, d i * r i = 1) :
    product A (fun i => dual (d i) (dd i)) *
      correctedForward A (fun i => dual (d i) (dd i)) (fun i => dual (r i) (dr i)) = 1 := by
  classical
  let projection := (TrivSqZeroExt.fstHom R R R).toRingHom
  let J := RingHom.ker projection
  have square_zero : J ^ 2 ≤ ⊥ := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    change TrivSqZeroExt.fst a = 0 at ha
    change TrivSqZeroExt.fst b = 0 at hb
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext
    · simp [ha, hb]
    · simp [ha, hb]
  have he (i : I) (hi : i ∈ A) :
      residual (dual (d i) (dd i)) (dual (r i) (dr i)) ∈ J := by
    change TrivSqZeroExt.fst (residual (dual (d i) (dd i)) (dual (r i) (dr i))) = 0
    simp [residual, dual, hr i hi]
  exact sub_eq_zero.mp (Ideal.mem_bot.mp (square_zero (corrected_forward_residual A _ _ J he)))

/-- The reverse correction kills the reciprocal residual to first order.
Input velocities may violate the uncorrected graph equation. -/
theorem correctedReverse_dual_graph (A : Finset I) (d dd : I → R) (s ds : R)
    (hs : product A d * s = 1) {i : I} (hi : i ∈ A) :
    dual (d i) (dd i) *
      correctedReverse A (fun k => dual (d k) (dd k)) (dual s ds) i = 1 := by
  let a := residual (product A (fun k => dual (d k) (dd k))) (dual s ds)
  have hprod : TrivSqZeroExt.fst (product A (fun k => dual (d k) (dd k))) = product A d := by
    change (TrivSqZeroExt.fstHom R R R) (∏ k ∈ A, dual (d k) (dd k)) = _
    rw [map_prod]
    simp [dual, product]
  have ha : TrivSqZeroExt.fst a = 0 := by
    simp only [a, residual, fst_sub, fst_mul, fst_one, hprod]
    simp [dual, hs]
  have hsq : a ^ 2 = 0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [ha]
  have he := corrected_reverse_residual A (fun k => dual (d k) (dd k)) (dual s ds) hi
  change _ - 1 = -a ^ 2 at he
  rw [hsq, neg_zero] at he
  exact sub_eq_zero.mp he

/-- For a unit graph equation the derivative of the reciprocal is forced by
the value and directional derivative of its pivot. -/
theorem dual_graph_derivative (p dp : R) (s : DualNumber R)
    (h : dual p dp * s = 1) :
    TrivSqZeroExt.snd s = -(TrivSqZeroExt.fst s)^2 * dp := by
  have h0 := congrArg TrivSqZeroExt.fst h
  have h1 := congrArg TrivSqZeroExt.snd h
  simp [dual] at h0
  simp [dual] at h1
  calc
    _ = (TrivSqZeroExt.snd s) * (p * TrivSqZeroExt.fst s) := by rw [h0, mul_one]
    _ = TrivSqZeroExt.fst s * (p * TrivSqZeroExt.snd s + dp * TrivSqZeroExt.fst s) -
        (TrivSqZeroExt.fst s)^2 * dp := by ring
    _ = _ := by
      rw [show p * TrivSqZeroExt.snd s + dp * TrivSqZeroExt.fst s = 0 by
        simpa [mul_comm] using h1]
      ring

/-- The ambient velocity discrepancy is the derivative of the uncorrected
residual multiplied by the reciprocal value. -/
theorem dual_graph_discrepancy (p dp : R) (s : DualNumber R)
    (h : p * s.fst = 1) :
    s.snd - (-(s.fst)^2 * dp) = s.fst * (residual (dual p dp) s).snd := by
  calc
    _ = s.snd * (p * s.fst) + s.fst ^ 2 * dp := by rw [h, mul_one]; ring
    _ = _ := by simp [residual, dual]; ring

/-- The two components give the point and tangent of a dual evaluation. -/
theorem dual_eq (q : DualNumber R) : q = dual q.fst q.snd := by
  apply TrivSqZeroExt.ext <;> simp [dual]

theorem dual_det_value (u v du dv : R) :
    (determinant (dual u du) (dual v dv)).fst = determinant u v := by
  unfold determinant
  rw [show (4 : DualNumber R) = 1 + 1 + 1 + 1 by norm_num]
  simp [dual]
  ring

theorem dual_det_eq (u v du dv : R) :
    determinant (dual u du) (dual v dv) =
      dual (determinant u v) (determinantDifferential u v du dv) := by
  calc
    _ = dual _ _ := dual_eq _
    _ = _ := by rw [dual_det_value, dual_determinant]

theorem dual_product_eq (A : Finset I) (d dd : I → R) :
    product A (fun k => dual (d k) (dd k)) =
      dual (product A d) (∑ k ∈ A, complement A d k * dd k) := by
  have hp : (product A (fun k => dual (d k) (dd k))).fst = product A d := by
    change (TrivSqZeroExt.fstHom R R R) (∏ k ∈ A, dual (d k) (dd k)) = _
    rw [map_prod]
    simp [dual, product]
  calc
    _ = dual _ _ := dual_eq _
    _ = _ := by rw [hp, dual_product]

open MvPolynomial

theorem correctedForwardPolynomial_derivative {G : Type*} (p : Partition I G) (j : G)
    (a w : Slot I I → R)
    (h : ∀ i ∈ p.members j, determinant (a (.u i)) (a (.v i)) * a (.reciprocal i) = 1) :
    let d := fun i => determinant (a (.u i)) (a (.v i))
    let dd := fun i => determinantDifferential (a (.u i)) (a (.v i)) (w (.u i)) (w (.v i))
    let output := eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
      (correctedForwardPolynomial p j)
    output.snd = -(output.fst)^2 * (∑ k ∈ p.members j, complement (p.members j) d k * dd k) := by
  dsimp only
  simp only [eval₂_eq_eval_map, map_correctedForwardPolynomial, eval_correctedForwardPolynomial]
  simp only [dual_det_eq]
  apply dual_graph_derivative
  rw [← dual_product_eq]
  exact correctedForward_dual_graph _ _ _ _ _ h

theorem correctedReversePolynomial_derivative {G : Type*} (p : Partition I G)
    (group : I → G) (i : I) (a w : Slot I G → R) (hi : i ∈ p.members (group i))
    (h : product (p.members (group i)) (fun k => determinant (a (.u k)) (a (.v k))) *
      a (.reciprocal (group i)) = 1) :
    let output := eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
      (correctedReversePolynomial p group i)
    output.snd = -(output.fst)^2 *
      determinantDifferential (a (.u i)) (a (.v i)) (w (.u i)) (w (.v i)) := by
  dsimp only
  simp only [eval₂_eq_eval_map, map_correctedReversePolynomial, eval_correctedReversePolynomial]
  simp only [dual_det_eq]
  exact dual_graph_derivative _ _ _ (correctedReverse_dual_graph _ _ _ _ _ h hi)

/-- The graph differential with an invertible reciprocal-row pivot. -/
def graphContraction {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) :
    PresentationContraction.Contraction
      (fromBlocks (1 : Matrix B B R) (0 : Matrix B E R) (0 : Matrix E B R) L *
        fromBlocks J 0 (-D) (1 : Matrix E E R)) J := by
  let U := fromBlocks (1 : Matrix B B R) (0 : Matrix B E R) (0 : Matrix E B R) L
  let V := fromBlocks (1 : Matrix B B R) (0 : Matrix B E R) (0 : Matrix E B R) Q
  have vu : V * U = 1 := by
    simp [U, V, fromBlocks_multiply, Matrix.fromBlocks_one, hQL]
  have uv : U * V = 1 := by
    simp [U, V, fromBlocks_multiply, Matrix.fromBlocks_one, hLQ]
  exact (PresentationContraction.Contraction.rowChange _ U V vu uv).trans
    (PresentationContraction.Contraction.append J D)

theorem graphContraction_i₀_mulVec {B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) (w : B → R) :
    (graphContraction J D L Q hQL hLQ).i₀ *ᵥ w = Sum.elim w (D *ᵥ w) := by
  simpa [graphContraction, PresentationContraction.Contraction.rowChange_trans_i₀] using
    PresentationContraction.Contraction.append_i₀_mulVec J D w

theorem graphContraction_p₀_mulVec {B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) (z : B ⊕ E → R) :
    (graphContraction J D L Q hQL hLQ).p₀ *ᵥ z = z ∘ Sum.inl := by
  simpa [graphContraction, PresentationContraction.Contraction.rowChange_trans_p₀] using
    PresentationContraction.Contraction.append_p₀_mulVec J D z

theorem graphContraction_p₁_mulVec {B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) (z : B ⊕ E → R) :
    (graphContraction J D L Q hQL hLQ).p₁ *ᵥ z = z ∘ Sum.inl := by
  unfold graphContraction
  exact PresentationContraction.Contraction.rowChange_append_p₁_mulVec _ _ _ _ _ _ _

theorem graphContraction_i₁_mulVec {B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) (z : B → R) :
    (graphContraction J D L Q hQL hLQ).i₁ *ᵥ z = Sum.elim z 0 := by
  unfold graphContraction
  exact PresentationContraction.Contraction.rowChange_append_i₁_mulVec _ _ _ _ _ _ _

theorem graphContraction_h {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    (J : Matrix B B R) (D : Matrix E B R) (L Q : Matrix E E R)
    (hQL : Q * L = 1) (hLQ : L * Q = 1) :
    (graphContraction J D L Q hQL hLQ).h = fromBlocks 0 0 0 Q := by
  unfold graphContraction
  exact PresentationContraction.Contraction.rowChange_append_h _ _ _ _ _ _

end Incidence.ReciprocalPartition
