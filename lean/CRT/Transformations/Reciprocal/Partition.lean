module

public import CRT.Transformations.IndependentPairProfiles
import Mathlib.Tactic.Ring

@[expose] public section

namespace Incidence.ReciprocalPartition

open scoped BigOperators
open MvPolynomial

variable {I G R S : Type*} [DecidableEq I] [CommRing R] [CommRing S]

/-- A finite partition, with the empty family represented by an empty set of groups. -/
structure Partition (I G : Type*) [DecidableEq I] where
  pairs : Finset I
  groups : Finset G
  members : G → Finset I
  nonempty : ∀ j ∈ groups, (members j).Nonempty
  inactive : ∀ j ∉ groups, members j = ∅
  unique : ∀ i, i ∈ pairs ↔ ∃! j, j ∈ groups ∧ i ∈ members j
  covers : ∀ j ∈ groups, members j ⊆ pairs

def determinant (u v : R) : R := 1 - 4 * u * v

def pairRows (x u v : R) : R × R := (u - x - v ^ 2, v - u ^ 2)

def product (A : Finset I) (d : I → R) : R := ∏ i ∈ A, d i

def complement (A : Finset I) (d : I → R) (i : I) : R := product (A.erase i) d

def forward (A : Finset I) (r : I → R) : R := product A r

def reverse (A : Finset I) (d : I → R) (s : R) (i : I) : R := s * complement A d i

def residual (d r : R) : R := d * r - 1

theorem complement_mul (A : Finset I) (d : I → R) {i : I} (hi : i ∈ A) :
    d i * complement A d i = product A d :=
  Finset.mul_prod_erase A d hi

omit [DecidableEq I] in
theorem forward_residual (A : Finset I) (d r : I → R) :
    residual (product A d) (forward A r) =
      product A (fun i => 1 + residual (d i) (r i)) - 1 := by
  simp only [residual, product, forward, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem reverse_residual (A : Finset I) (d : I → R) (s : R) {i : I} (hi : i ∈ A) :
    residual (d i) (reverse A d s i) = residual (product A d) s := by
  unfold residual reverse
  rw [show d i * (s * complement A d i) = (d i * complement A d i) * s by ring,
    complement_mul A d hi]

theorem reverse_forward (A : Finset I) (d r : I → R)
    (hr : ∀ i ∈ A, d i * r i = 1) {i : I} (hi : i ∈ A) :
    reverse A d (forward A r) i = r i := by
  have h : product A d * forward A r = 1 := by
    have h := forward_residual A d r
    have hp : product A (fun i => 1 + residual (d i) (r i)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [residual, hr i hi]
    rw [hp, sub_self] at h
    exact sub_eq_zero.mp h
  have hk : d i * reverse A d (forward A r) i = 1 := by
    have he := reverse_residual A d (forward A r) hi
    exact sub_eq_zero.mp (by simpa [residual, h] using he)
  calc
    reverse A d (forward A r) i = reverse A d (forward A r) i * (d i * r i) := by rw [hr i hi, mul_one]
    _ = r i := by rw [← mul_assoc, mul_comm (reverse A d (forward A r) i), hk, one_mul]

theorem forward_reverse (A : Finset I) (d : I → R) (s : R)
    (hs : product A d * s = 1) :
    forward A (reverse A d s) = s := by
  have hr (i : I) (hi : i ∈ A) : residual (d i) (reverse A d s i) = 0 := by
    rw [reverse_residual A d s hi, residual, hs, sub_self]
  have h := forward_residual A d (reverse A d s)
  have hp : product A (fun i => 1 + residual (d i) (reverse A d s i)) = 1 := by
    unfold product
    exact Finset.prod_eq_one fun i hi => by rw [hr i hi, add_zero]
  have hk : product A d * forward A (reverse A d s) = 1 :=
    sub_eq_zero.mp (by rw [hp, sub_self] at h; exact h)
  calc
    forward A (reverse A d s) = forward A (reverse A d s) * (product A d * s) := by rw [hs, mul_one]
    _ = s := by rw [← mul_assoc, mul_comm (forward A (reverse A d s)), hk, one_mul]

omit [DecidableEq I] in
theorem map_forward (f : R →+* S) (A : Finset I) (r : I → R) :
    f (forward A r) = forward A (f ∘ r) := map_prod f r A

theorem map_reverse (f : R →+* S) (A : Finset I) (d : I → R) (s : R) (i : I) :
    f (reverse A d s i) = reverse A (f ∘ d) (f s) i := by
  simp only [reverse, complement, product, map_mul, map_prod, Function.comp_apply]

theorem unit_of_group_reciprocal (A : Finset I) (d : I → R) (s : R)
    (hs : product A d * s = 1) {i : I} (hi : i ∈ A) : IsUnit (d i) := by
  have he := reverse_residual A d s hi
  have h : d i * reverse A d s i = 1 := sub_eq_zero.mp (by simpa [residual, hs] using he)
  exact ⟨⟨d i, reverse A d s i, h, by simpa [mul_comm] using h⟩, rfl⟩

omit [DecidableEq I] in
theorem forward_singleton (i : I) (r : I → R) :
    forward {i} r = r i := by simp [forward, product]

theorem reverse_singleton (i : I) (d : I → R) (s : R) :
    reverse {i} d s i = s := by simp [reverse, complement, product]

omit [DecidableEq I] in
theorem forward_empty (r : I → R) : forward ∅ r = 1 := by simp [forward, product]

/-- Slots shared by the two polynomial presentations, with an endpoint-specific
reciprocal family. The clock is retained as a coordinate. -/
inductive Slot (I K : Type*)
  | clock
  | u (i : I)
  | v (i : I)
  | reciprocal (k : K)

/-- Polynomial substitution from the singleton presentation to the grouped presentation. -/
noncomputable def forwardPolynomial (p : Partition I G) :
    Slot I G → MvPolynomial (Slot I I) R
  | .clock => X .clock
  | .u i => X (.u i)
  | .v i => X (.v i)
  | .reciprocal j => forward (p.members j) (fun i => X (.reciprocal i))

/-- Polynomial substitution for a pair in the specified group. -/
noncomputable def reversePolynomial (p : Partition I G) (group : I → G) :
    Slot I I → MvPolynomial (Slot I G) R
  | .clock => X .clock
  | .u i => X (.u i)
  | .v i => X (.v i)
  | .reciprocal i => reverse (p.members (group i))
      (fun k => determinant (X (.u k)) (X (.v k))) (X (.reciprocal (group i))) i

theorem eval_forwardPolynomial (p : Partition I G) (a : Slot I I → R) (j : G) :
    eval a (forwardPolynomial p (.reciprocal j)) =
      forward (p.members j) (fun i => a (.reciprocal i)) := by
  simp [forwardPolynomial, forward, product, map_prod]

theorem eval_reversePolynomial (p : Partition I G) (group : I → G)
    (a : Slot I G → R) (i : I) :
    eval a (reversePolynomial p group (.reciprocal i)) =
      reverse (p.members (group i)) (fun k => determinant (a (.u k)) (a (.v k)))
        (a (.reciprocal (group i))) i := by
  simp [reversePolynomial, reverse, complement, product, map_prod, determinant]

theorem Partition.selected_group (p : Partition I G) (group : I → G)
    (hg : ∀ i ∈ p.pairs, group i ∈ p.groups ∧ i ∈ p.members (group i))
    {j : G} (hj : j ∈ p.groups) {i : I} (hi : i ∈ p.members j) :
    group i = j := by
  have hp := p.covers j hj hi
  obtain ⟨k, _, hk⟩ := (p.unique i).mp hp
  exact (hk _ (hg i hp)).trans (hk _ ⟨hj, hi⟩).symm

/-- Reconstruction at every active pair, for any choice of group selector
satisfying the partition's membership relation. -/
theorem Partition.reverse_forward (p : Partition I G) (group : I → G)
    (hg : ∀ i ∈ p.pairs, group i ∈ p.groups ∧ i ∈ p.members (group i))
    (d r : I → R) (hr : ∀ i ∈ p.pairs, d i * r i = 1)
    {i : I} (hi : i ∈ p.pairs) :
    reverse (p.members (group i)) d (forward (p.members (group i)) r) i = r i :=
  ReciprocalPartition.reverse_forward _ d r
    (fun k hk => hr k (p.covers _ (hg i hi).1 hk)) (hg i hi).2

theorem Partition.forward_reverse (p : Partition I G) (group : I → G)
    (hg : ∀ i ∈ p.pairs, group i ∈ p.groups ∧ i ∈ p.members (group i))
    (d : I → R) (s : G → R) {j : G} (hj : j ∈ p.groups)
    (hs : product (p.members j) d * s j = 1) :
    forward (p.members j) (fun i => reverse (p.members (group i)) d (s (group i)) i) = s j := by
  unfold forward product
  calc
    _ = ∏ i ∈ p.members j, reverse (p.members j) d (s j) i := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp only
      rw [p.selected_group group hg hj hi]
    _ = s j := ReciprocalPartition.forward_reverse _ d _ hs

end Incidence.ReciprocalPartition
