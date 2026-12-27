module

public import CRT.Algebraic.Observation.RobustMarket

/-!
# A dual certificate for price
Weights include the normalization of each test vector. A separate
allowance can absorb the contribution of every free label.
-/

@[expose] public section
noncomputable section
namespace Incidence.Recovery
variable {I X Z : Type} [Fintype Z] {Y : I → Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
  (D : ∀ i, X →ₗ[ℂ] Y i)

/-- A positive combination of rank-one tests of total trace one. -/
structure Witness (Z X : Type) [Fintype Z] [NormedAddCommGroup X] where
  /-- Signal directions, with no completeness requirement. -/
  point : Z → X
  /-- Nonnegative coefficients. -/
  weight : Z → ℝ
  /-- Positivity keeps every lower bound valid. -/
  positive : ∀ z, 0 ≤ weight z
  /-- Total trace. -/
  traceOne : ∑ z, weight z * ‖point z‖^2 = 1

variable (w : Witness Z X) {δ ε B : ℝ}

/-- The score of one labelled offer on the test ensemble. -/
def score (i : I) := ∑ z, w.weight z * ‖D i (w.point z)‖^2

/-- Any attained floor is bounded by the sum of scores. -/
theorem dual {s : Finset I} {c : ℝ} (h : Floor (stack D s) c) :
    c ≤ ∑ i ∈ s, score D w i := by
  unfold score
  rw [Finset.sum_comm]
  calc
    c = c * (∑ z, w.weight z * ‖w.point z‖^2) := by rw [w.traceOne,mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.mul_sum,mul_left_comm,← energy]
      exact mul_le_mul_of_nonneg_left (h _) (w.positive z)

variable [FiniteDimensional ℂ X] (ok : Finset I → Prop) (price : I → ℝ)
  (hd : 0 < δ) (he : 0 < ε)
include hd he

/-- Any strict upper certificate on all affordable scores excludes recovery. -/
theorem exclude (small : ∀ s, ok s → (∑ i ∈ s, price i) ≤ B →
    (∑ i ∈ s, score D w i) < (δ/ε)^2) : ¬ Buys D ok price B δ ε := by
  rintro ⟨s,m,p,r⟩
  exact (small s m p).not_ge (dual D w ((feasible _ hd he).mp r))

variable [Fintype I] {rate : ℝ} (extra : I → ℝ)
  (hr : 0 ≤ rate) (ha : ∀ i, 0 ≤ extra i)
  (cap : ∀ i, score D w i ≤ extra i + rate * price i)
include hr ha cap

/-- Price bound without subset enumeration. Charge the entire allowance
once even if some of its labels are forbidden. -/
theorem efficient (b : Buys D ok price B δ ε) :
    (δ/ε)^2 ≤ (∑ i, extra i) + rate * B := by
  obtain ⟨s,_,p,r⟩ := b
  refine (dual D w ((feasible _ hd he).mp r)).trans ?_
  apply le_trans (Finset.sum_le_sum (fun i (_ : i ∈ s) => cap i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => ha i)) (mul_le_mul_of_nonneg_left p hr)

/-- A matching permitted primal set certifies least price. -/
theorem certify (pos : 0 < rate) (s : Finset I) (allow : ok s)
    (gain : Floor (stack D s) ((δ/ε)^2))
    (tight : (∑ i, extra i) + rate * (∑ i ∈ s, price i) = (δ/ε)^2) :
    IsLeast {b | Buys D ok price b δ ε} (∑ i ∈ s, price i) := by
  refine ⟨⟨s,allow,le_rfl,(feasible _ hd he).mpr gain⟩,?_⟩
  intro b r
  have t := efficient D w ok price hd he extra hr ha cap (B := b) r
  rw [← tight] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_left t) pos
end Incidence.Recovery
