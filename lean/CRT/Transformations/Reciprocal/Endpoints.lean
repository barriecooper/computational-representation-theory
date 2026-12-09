module

public import CRT.Transformations.Reciprocal.Comparison
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.ReciprocalPartition

open Matrix PresentationContraction
open scoped BigOperators

variable {R I E G : Type*} [CommRing R]
variable [Fintype I] [DecidableEq I]

/-- The two entries of the determinant gradient for a single pair. -/
def pairGradient (u v : I → R) (i : I) (k : Fin 2) : R :=
  if k = 0 then -4 * v i else -4 * u i

def pairJacobian (u v : I → R) : Matrix (Fin 2 × I) (Fin 2 × I) R :=
  blockDiagonal fun i => fun k l =>
    if k = l then 1 else if k = 0 then -2 * v i else -2 * u i

theorem pairJacobian_apply_velocity (u v : I → R) (w : Fin 2 × I → R) (i : I) :
    ((pairJacobian u v *ᵥ w) (0, i), (pairJacobian u v *ᵥ w) (1, i)) =
      pairDifferential (u i) (v i) (w (0, i)) (w (1, i)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [pairJacobian, Matrix.blockDiagonal, ite_mul, pairDifferential, sub_eq_add_neg]
  exact add_comm _ _

/-- Relative derivative of each inverse graph in the fixed pair coordinates. -/
def graphGradient (members : E → Finset I) (u v : I → R) (inv : E → R) :
    Matrix E (Fin 2 × I) R := fun j k =>
  if k.2 ∈ members j then
    -(inv j)^2 * (complement (members j) (fun i => determinant (u i) (v i)) k.2 *
      pairGradient u v k.2 k.1)
  else 0

theorem graphGradient_apply_velocity (members : E → Finset I) (u v : I → R) (inv : E → R)
    (w : Fin 2 × I → R) (j : E) :
    (graphGradient members u v inv *ᵥ w) j =
      -(inv j)^2 * ∑ i ∈ members j,
        complement (members j) (fun i => determinant (u i) (v i)) i *
          determinantDifferential (u i) (v i) (w (0, i)) (w (1, i)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [graphGradient, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [pairGradient, determinantDifferential]
  ring

/-- The reciprocal row differential on an arbitrary ambient velocity.
The identity uses only consistency of the base point. -/
theorem reciprocal_row_derivative (p dp r dr : R) (h : p * r = 1) :
    (residual (dual p dp) (dual r dr)).snd = p * (dr - (-(r ^ 2) * dp)) := by
  have hmul : p * (-(r ^ 2) * dp) = -(dp * r) := by
    calc
      _ = -(p * r) * (dp * r) := by ring
      _ = _ := by rw [h]; ring
  rw [mul_sub, hmul]
  simp [residual, dual, add_comm, sub_eq_add_neg]

/-- A compatible point gives explicit singleton and grouped evaluated
complexes, using the same relative pair Jacobian. -/
def endpointComparison [Fintype G] [DecidableEq G]
    (members : G → Finset I) (u v r : I → R) (s : G → R)
    (hr : ∀ i, determinant (u i) (v i) * r i = 1)
    (hs : ∀ j, product (members j) (fun i => determinant (u i) (v i)) * s j = 1) :
    Comparison
      (graphJacobian (pairJacobian u v) (graphGradient (fun i => {i}) u v r)
        (fun i => determinant (u i) (v i)))
      (graphJacobian (pairJacobian u v) (graphGradient members u v s)
        (fun j => product (members j) (fun i => determinant (u i) (v i)))) :=
  compareDiagonalGraphs (pairJacobian u v) (graphGradient (fun i => {i}) u v r)
    (graphGradient members u v s) _ r _ s hr hs

open MvPolynomial

/-- The value part of a dual evaluation is ordinary evaluation of the
original polynomial. -/
theorem eval_dual_fst {K : Type*} (P : MvPolynomial K R) (a w : K → R) :
    (eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k)) P).fst = eval a P := by
  let f := (TrivSqZeroExt.fstHom R R R).toRingHom
  change f (eval₂ _ _ P) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : f.comp (TrivSqZeroExt.inlHom R R) = RingHom.id R := by
    ext x
    simp [f]
  rw [hf]
  have ha : (fun k => f (dual (a k) (w k))) = a := by
    funext k
    simp [f, dual]
  rw [ha, eval₂_id]

omit [Fintype I] [DecidableEq I] in
private theorem forward_unit (A : Finset I) (d r : I → R) (hr : ∀ i ∈ A, d i * r i = 1) :
    product A d * forward A r = 1 := by
  apply sub_eq_zero.mp
  change residual (product A d) (forward A r) = 0
  rw [forward_residual]
  have hp : product A (fun i => 1 + residual (d i) (r i)) = 1 :=
    Finset.prod_eq_one fun i hi => by simp [residual, hr i hi]
  rw [hp, sub_self]

private theorem reciprocal_unique (d r s : R) (hr : d * r = 1) (hs : d * s = 1) : r = s := by
  calc
    r = r * (d * s) := by rw [hs, mul_one]
    _ = s * (d * r) := by ring
    _ = s := by rw [hr, mul_one]

/-- The grouped component of the chosen degree-zero chain map agrees
with the actual derivative of the corrected polynomial. -/
theorem forward_gradient_is_derivative (p : Partition I G) (a w : Slot I I → R)
    (s : G → R) (j : G)
    (hr : ∀ i ∈ p.members j, determinant (a (.u i)) (a (.v i)) * a (.reciprocal i) = 1)
    (hs : product (p.members j) (fun i => determinant (a (.u i)) (a (.v i))) * s j = 1) :
    (eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
      (correctedForwardPolynomial p j)).snd =
      (graphGradient p.members (fun i => a (.u i)) (fun i => a (.v i)) s *ᵥ
        (fun k => if k.1 = 0 then w (.u k.2) else w (.v k.2))) j := by
  rw [correctedForwardPolynomial_derivative p j a w hr, eval_dual_fst,
    eval_correctedForwardPolynomial, correctedForward_eq_forward _ _ _ hr,
    graphGradient_apply_velocity]
  have h := reciprocal_unique _ _ _ (forward_unit (p.members j) _ _ hr) hs
  rw [h]
  simp

/-- The singleton component of the reverse chain map has the same
directional derivative as its corrected ambient polynomial. -/
theorem reverse_gradient_is_derivative (p : Partition I G) (group : I → G) (i : I)
    (a w : Slot I G → R) (r : I → R) (hi : i ∈ p.members (group i))
    (hr : determinant (a (.u i)) (a (.v i)) * r i = 1)
    (hs : product (p.members (group i)) (fun k => determinant (a (.u k)) (a (.v k))) *
      a (.reciprocal (group i)) = 1) :
    (eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
      (correctedReversePolynomial p group i)).snd =
      (graphGradient (fun k : I => {k}) (fun k => a (.u k)) (fun k => a (.v k)) r *ᵥ
        (fun k => if k.1 = 0 then w (.u k.2) else w (.v k.2))) i := by
  rw [correctedReversePolynomial_derivative p group i a w hi hs, eval_dual_fst,
    eval_correctedReversePolynomial, correctedReverse_eq_reverse _ _ _ _ hs,
    graphGradient_apply_velocity]
  have hrev := reverse_residual (p.members (group i))
    (fun k => determinant (a (.u k)) (a (.v k))) (a (.reciprocal (group i))) hi
  have h := reciprocal_unique _ _ _ (sub_eq_zero.mp (by simpa [residual, hs] using hrev)) hr
  rw [h]
  simp [complement, product]

/-- At a compatible point, the grouped component of the selected matrix
map is the corrected polynomial's directional derivative. -/
theorem endpoint_forward_derivative [Fintype G] [DecidableEq G]
    (p : Partition I G) (a w : Slot I I → R) (s : G → R) (j : G)
    (hr : ∀ i, determinant (a (.u i)) (a (.v i)) * a (.reciprocal i) = 1)
    (hs : ∀ j, product (p.members j) (fun i => determinant (a (.u i)) (a (.v i))) * s j = 1) :
    let C := endpointComparison p.members (fun i => a (.u i)) (fun i => a (.v i))
      (fun i => a (.reciprocal i)) s hr hs
    let dz := Sum.elim (fun k : Fin 2 × I => if k.1 = 0 then w (.u k.2) else w (.v k.2))
      (fun i => w (.reciprocal i))
    (C.forward.degreeZero *ᵥ dz) (.inr j) =
      (eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
        (correctedForwardPolynomial p j)).snd := by
  dsimp only
  rw [endpointComparison, compareDiagonalGraphs_forward_zero]
  exact (forward_gradient_is_derivative p a w s j (fun i _ => hr i) (hs j)).symm

theorem endpoint_reverse_derivative [Fintype G] [DecidableEq G]
    (p : Partition I G) (group : I → G) (a w : Slot I G → R) (r : I → R) (i : I)
    (hi : i ∈ p.members (group i))
    (hr : ∀ i, determinant (a (.u i)) (a (.v i)) * r i = 1)
    (hs : ∀ j, product (p.members j) (fun i => determinant (a (.u i)) (a (.v i))) *
      a (.reciprocal j) = 1) :
    let C := endpointComparison p.members (fun i => a (.u i)) (fun i => a (.v i)) r
      (fun j => a (.reciprocal j)) hr hs
    let dz := Sum.elim (fun k : Fin 2 × I => if k.1 = 0 then w (.u k.2) else w (.v k.2))
      (fun j => w (.reciprocal j))
    (C.reverse.degreeZero *ᵥ dz) (.inr i) =
      (eval₂ (TrivSqZeroExt.inlHom R R) (fun k => dual (a k) (w k))
        (correctedReversePolynomial p group i)).snd := by
  dsimp only
  rw [endpointComparison, compareDiagonalGraphs_reverse_zero]
  exact (reverse_gradient_is_derivative p group i a w r hi (hr i) (hs (group i))).symm

/-- At the unit graph over the integers, a pure reciprocal velocity is
inconsistent with a fixed pivot. The uncorrected coordinate retains that
velocity, whereas the corrected coordinate kills it. -/
theorem singleton_inconsistent_velocity :
    let d := fun _ : Unit => dual (1 : ℤ) 0
    let r := fun _ : Unit => dual (1 : ℤ) 1
    (forward {()} r).snd = 1 ∧ (correctedForward {()} d r).snd = 0 := by
  simp [forward, product, correctedForward, residual, dual]

end Incidence.ReciprocalPartition
