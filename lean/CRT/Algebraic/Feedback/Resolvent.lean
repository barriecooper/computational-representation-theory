module

public import CRT.Algebraic.Feedback.RankedComparison
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Incidence.AffineFeedback

open PowerSeries Matrix

section Series

variable {K : Type*} [Ring K]

/-- Coefficients live in a possibly noncommutative ring, such as square
matrices. The formal variable is central. -/
def resolvent (a : K) : PowerSeries K := PowerSeries.mk (a ^ ·)

theorem formalVariable_commutes (s : PowerSeries K) : PowerSeries.X * s = s * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simpa only [pow_one] using
      (PowerSeries.coeff_X_pow_mul s 1 n).trans (PowerSeries.coeff_mul_X_pow s 1 n).symm

theorem state_mul_resolvent (a : K) :
    (1 - PowerSeries.X * PowerSeries.C a) * resolvent a = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul, mul_assoc, resolvent]
  | succ n =>
    rw [sub_mul, one_mul, mul_assoc, map_sub]
    have h := PowerSeries.coeff_X_pow_mul (PowerSeries.C a * resolvent a) 1 n
    simp only [pow_one] at h
    rw [h, PowerSeries.coeff_C_mul]
    simp [resolvent, pow_succ']

theorem resolvent_mul_state (a : K) :
    resolvent a * (1 - PowerSeries.X * PowerSeries.C a) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_mul_C]
    simp [resolvent]
  | succ n =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_mul_C]
    have h := PowerSeries.coeff_mul_X_pow (resolvent a) 1 n
    simp only [pow_one] at h
    rw [h]
    simp [resolvent, pow_succ]

noncomputable def finiteTransfer (a : K) (n : Nat) : K := ∑ k ∈ Finset.range n, coeff k (resolvent a)

theorem finiteTransfer_mul_state (a : K) (n : Nat) :
    finiteTransfer a n * (1 - a) = 1 - a ^ n := by
  simpa [finiteTransfer, resolvent] using geom_sum_mul_neg a n

theorem state_mul_finiteTransfer (a : K) (n : Nat) :
    (1 - a) * finiteTransfer a n = 1 - a ^ n := by
  simpa [finiteTransfer, resolvent] using mul_neg_geom_sum a n

/-- The finite formal truncation retains the indeterminate, unlike
`finiteTransfer`, which sums the coefficients in the base ring. -/
noncomputable def formalTruncation (a : K) (n : Nat) : PowerSeries K :=
  ∑ k ∈ Finset.range n, PowerSeries.C (a ^ k) * PowerSeries.X ^ k

theorem formalTruncation_geometric (a : K) (n : Nat) :
    formalTruncation a n = ∑ k ∈ Finset.range n, (PowerSeries.X * PowerSeries.C a) ^ k := by
  apply Finset.sum_congr rfl
  intro k _
  have h : Commute (PowerSeries.C a) (PowerSeries.X : PowerSeries K) :=
    (formalVariable_commutes (PowerSeries.C a)).symm
  rw [← h.eq, h.mul_pow, map_pow]

theorem formalTruncation_remainders (a : K) (n : Nat) :
    (1 - PowerSeries.X * PowerSeries.C a) * formalTruncation a n =
        1 - (PowerSeries.X * PowerSeries.C a) ^ n ∧
      formalTruncation a n * (1 - PowerSeries.X * PowerSeries.C a) =
        1 - (PowerSeries.X * PowerSeries.C a) ^ n := by
  rw [formalTruncation_geometric]
  exact ⟨mul_neg_geom_sum _ n, geom_sum_mul_neg _ n⟩

theorem coeff_eq_zero_of_nilpotent (a : K) {n k : Nat} (hn : a ^ n = 0) (hk : n ≤ k) :
    coeff k (resolvent a) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [resolvent, PowerSeries.coeff_mk, pow_add, hn, zero_mul]

theorem resolvent_eq_finite_of_nilpotent (a : K) {n : Nat} (hn : a ^ n = 0) :
    resolvent a = ∑ k ∈ Finset.range n, PowerSeries.C (a ^ k) * PowerSeries.X ^ k := by
  ext k
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp [resolvent]
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [coeff_eq_zero_of_nilpotent a hn (Nat.le_of_not_gt hk)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne : k ≠ j := fun e => hk (e.symm ▸ Finset.mem_range.mp hj)
    simp [hne]

end Series

theorem resolvent_coeff_pathWeight {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (k : Nat) (i j : ι) :
    (coeff k (resolvent A)) i j = pathWeight A k i j :=
  by rw [resolvent, PowerSeries.coeff_mk, pathWeight_eq_pow]

theorem finiteTransfer_ranked {r t : Nat} (p : MELMultivariateArithmetic.Program r t) :
    finiteTransfer (ProductWitnessQuiver.propagation p) t = ProductWitnessQuiver.transfer p :=
  by simp [finiteTransfer, resolvent, ProductWitnessQuiver.transfer, ProductWitnessQuiver.pathSum]

/-- For the repository's actual ranked coefficient injection and readout,
the finite path coefficients give the existing derivative of the readout. -/
theorem ranked_readout_finiteTransfer {r t : Nat} {κ : Type}
    (p : ProjectiveProductPrograms.TupleProgram r t κ)
    (d : ProductWitnessTangent.Direction r t κ) :
    ProductWitnessTangent.J p d =
      (ProductWitnessQuiver.readoutPropagation p) *ᵥ
        (finiteTransfer (ProductWitnessQuiver.propagation p.program) t *ᵥ
          ProductWitnessQuiver.injection p.program d.1) +
        ProductWitnessQuiver.readoutInjection p d.2 := by
  rw [finiteTransfer_ranked, ProductWitnessQuiver.readout_transfer]

end Incidence.AffineFeedback
