module

public import CRT.Transformations.Reciprocal.Partition
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.ReciprocalPartition

open scoped BigOperators

variable {I R : Type*} [DecidableEq I] [CommRing R]

theorem product_sub_one_mem (A : Finset I) (e : I → R) (J : Ideal R)
    (he : ∀ i ∈ A, e i ∈ J) : product A (fun i => 1 + e i) - 1 ∈ J := by
  induction A using Finset.induction_on with
  | empty => simp [product]
  | insert i A hi ih =>
    have hA := ih fun k hk => he k (Finset.mem_insert_of_mem hk)
    have hii := he i (Finset.mem_insert_self i A)
    simp only [product, Finset.prod_insert hi]
    have h := J.add_mem hA (J.mul_mem_left (product A (fun k => 1 + e k)) hii)
    convert h using 1
    unfold product
    ring

omit [DecidableEq I] in
theorem forward_rows (A : Finset I) (d r : I → R) (s : R) :
    let P := product A d
    let a := forward A r
    let T := product A (fun i => 1 + residual (d i) (r i)) - 1
    residual P s = P * (s - a) + T ∧ s - a = a * residual P s - s * T := by
  dsimp
  rw [← forward_residual]
  unfold residual
  constructor <;> ring

theorem reverse_rows (A : Finset I) (d r : I → R) (s : R) {i : I} (hi : i ∈ A) :
    let b := reverse A d s i
    let g := residual (product A d) s
    residual (d i) (r i) = d i * (r i - b) + g ∧
      r i - b = b * residual (d i) (r i) - r i * g := by
  dsimp
  rw [← reverse_residual A d s hi]
  unfold residual
  constructor <;> ring

omit [DecidableEq I] in
/-- The common determinant-unit domain as a predicate on ring-valued points. -/
theorem unit_product_iff (A : Finset I) (d : I → R) :
    IsUnit (product A d) ↔ ∀ i ∈ A, IsUnit (d i) :=
  IsUnit.prod_iff

def correctedForward (A : Finset I) (d r : I → R) : R :=
  forward A r * (1 - ∑ i ∈ A, residual (d i) (r i))

def correctedReverse (A : Finset I) (d : I → R) (s : R) (i : I) : R :=
  reverse A d s i * (1 - residual (product A d) s)

theorem corrected_reverse_residual (A : Finset I) (d : I → R) (s : R)
    {i : I} (hi : i ∈ A) :
    residual (d i) (correctedReverse A d s i) = -(residual (product A d) s)^2 := by
  have h : d i * reverse A d s i = product A d * s := by
    unfold reverse
    rw [show d i * (s * complement A d i) = (d i * complement A d i) * s by ring,
      complement_mul A d hi]
  unfold correctedReverse residual
  rw [← mul_assoc, h]
  ring

theorem product_linear_term (A : Finset I) (e : I → R) (J : Ideal R)
    (he : ∀ i ∈ A, e i ∈ J) :
    product A (fun i => 1 + e i) - 1 - (∑ i ∈ A, e i) ∈ J ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [product]
  | insert i A hi ih =>
    have hA : ∀ k ∈ A, e k ∈ J := fun k hk => he k (Finset.mem_insert_of_mem hk)
    have hii := he i (Finset.mem_insert_self i A)
    have hmul := Ideal.mul_mem_mul hii (product_sub_one_mem A e J hA)
    rw [← pow_two] at hmul
    have h := (J ^ 2).add_mem (ih hA) hmul
    rw [Finset.sum_insert hi]
    simp only [product, Finset.prod_insert hi]
    convert h using 1
    unfold product
    ring

theorem corrected_forward_residual (A : Finset I) (d r : I → R) (J : Ideal R)
    (he : ∀ i ∈ A, residual (d i) (r i) ∈ J) :
    residual (product A d) (correctedForward A d r) ∈ J ^ 2 := by
  let e := fun i => residual (d i) (r i)
  let T := product A (fun i => 1 + e i) - 1
  let E := ∑ i ∈ A, e i
  have hT : T ∈ J := product_sub_one_mem A e J he
  have hE : E ∈ J := J.sum_mem he
  have hlin : T - E ∈ J ^ 2 := product_linear_term A e J he
  have hmul := Ideal.mul_mem_mul hT hE
  rw [← pow_two] at hmul
  have hf : product A d * forward A r = 1 + T := by
    have h := forward_residual A d r
    change product A d * forward A r - 1 = T at h
    rw [← h]
    ring
  change product A d * (forward A r * (1 - E)) - 1 ∈ J ^ 2
  rw [← mul_assoc, hf]
  convert (J ^ 2).sub_mem hlin hmul using 1
  ring

open MvPolynomial

variable {G : Type*}

/-- The specified corrected ambient polynomial for a group reciprocal. -/
noncomputable def correctedForwardPolynomial (p : Partition I G) (j : G) :
    MvPolynomial (Slot I I) R :=
  correctedForward (p.members j) (fun i => determinant (X (.u i)) (X (.v i)))
    (fun i => X (.reciprocal i))

/-- The specified corrected ambient polynomial for a singleton reciprocal. -/
noncomputable def correctedReversePolynomial (p : Partition I G) (group : I → G) (i : I) :
    MvPolynomial (Slot I G) R :=
  correctedReverse (p.members (group i)) (fun k => determinant (X (.u k)) (X (.v k)))
    (X (.reciprocal (group i))) i

theorem eval_correctedForwardPolynomial (p : Partition I G) (a : Slot I I → R) (j : G) :
    eval a (correctedForwardPolynomial p j) =
      correctedForward (p.members j) (fun i => determinant (a (.u i)) (a (.v i)))
        (fun i => a (.reciprocal i)) := by
  simp [correctedForwardPolynomial, correctedForward, forward, product, determinant,
    residual, map_prod, map_sum]

theorem eval_correctedReversePolynomial (p : Partition I G) (group : I → G)
    (a : Slot I G → R) (i : I) :
    eval a (correctedReversePolynomial p group i) =
      correctedReverse (p.members (group i)) (fun k => determinant (a (.u k)) (a (.v k)))
        (a (.reciprocal (group i))) i := by
  simp [correctedReversePolynomial, correctedReverse, reverse, complement, product,
    determinant, residual, map_prod]

theorem map_correctedForwardPolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (p : Partition I G) (j : G) :
    MvPolynomial.map f (correctedForwardPolynomial p j) = correctedForwardPolynomial p j := by
  simp [correctedForwardPolynomial, correctedForward, forward, product, determinant,
    residual, map_prod, map_sum]

theorem map_correctedReversePolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (p : Partition I G) (group : I → G) (i : I) :
    MvPolynomial.map f (correctedReversePolynomial p group i) = correctedReversePolynomial p group i := by
  simp [correctedReversePolynomial, correctedReverse, reverse, complement, product,
    determinant, residual, map_prod]

omit [DecidableEq I] in
theorem correctedForward_eq_forward (A : Finset I) (d r : I → R)
    (h : ∀ i ∈ A, d i * r i = 1) : correctedForward A d r = forward A r := by
  have hs : (∑ i ∈ A, residual (d i) (r i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [residual, h i hi]
  simp [correctedForward, hs]

theorem correctedReverse_eq_reverse (A : Finset I) (d : I → R) (s : R) (i : I)
    (h : product A d * s = 1) : correctedReverse A d s i = reverse A d s i := by
  simp [correctedReverse, residual, h]

end Incidence.ReciprocalPartition
