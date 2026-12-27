module

public import CRT.Algebraic.Deformation.Lifting.SquareRecovery
public import CRT.Algebraic.Deformation.Lifting.FourierMoments

/-!
# From coefficient vectors to products
Use realise to turn independently chosen coordinates into admissible data.
Use splitEval for the reverse direction. The Vandermonde criterion follows
from the root count without a determinant formula.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}

/-- Unobserved powers n through 2n−2. -/
def high (z : Fin n → ℂ) : Matrix (Fin n) (Fin (n-1)) ℂ :=
  fun j l => z j ^ (n+l.val)

/-- Polynomial with prescribed initial coefficients and no tail. -/
def series (x : Fin n → ℂ) := ∑ i, C (x i)*X^i.val

/-- Exact coefficient lookup, including the zero extension. -/
theorem seriesCoeff (x : Fin n → ℂ) (j : ℕ) :
    (series x).coeff j = if h : j < n then x ⟨j,h⟩ else 0 := by
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨j,h⟩ : Fin n)]
    · simp
    · intro i _ ne
      exact ite_eq_right fun e => ne (Fin.ext e.symm)
    · simp
  next h =>
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- Degree bound for a nonempty coefficient vector. -/
theorem seriesDegree (hn : 0 < n) (x : Fin n → ℂ) : (series x).natDegree < n := by
  apply Nat.lt_of_le_of_lt _ (show n-1 < n by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  omega


/-- Distinct nodes are exactly the invertible square designs. -/
theorem nodeUnit (hn : 2 ≤ n) : IsUnit (nodeMatrix z) ↔ Function.Injective z := by
  constructor
  · intro h i j eq
    obtain ⟨x,e⟩ := mulVec_surjective_iff_isUnit.mpr h (fun k => if k = i then (1:ℂ) else 0)
    have w : (nodeMatrix z *ᵥ x) i = (nodeMatrix z *ᵥ x) j := by
      simp only [mulVec,dotProduct,nodeMatrix,eq]
    by_contra ne
    simp [e,Ne.symm ne] at w
  intro h
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  have w : series (x-y) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h
    · intro i
      rw [eval_eq_sum_range' (seriesDegree (by omega) _),← Fin.sum_univ_eq_sum_range]
      simp only [seriesCoeff,dite_eq_left (Fin.isLt _),mul_comm]
      change (nodeMatrix z *ᵥ (x-y)) i = 0
      rw [mulVec_sub,e,sub_self];rfl
    simpa using seriesDegree (by omega : 0 < n) (x-y)
  funext i
  have a := congrArg (fun q : ℂ[X] => q.coeff i.val) w
  simpa [seriesCoeff,i.isLt,sub_eq_zero] using a

/-- Split an actual sample into the signal and nuisance blocks. -/
theorem splitEval (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.natDegree ≤ 2*n-2) (j : Fin n) :
    p.eval (z j) = (nodeMatrix z *ᵥ (fun i => p.coeff i.val) +
      high z *ᵥ (fun i => p.coeff (n+i.val))) j := by
  rw [eval_eq_sum_range' (show p.natDegree < n+(n-1) by omega),Finset.sum_range_add,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [Pi.add_apply,mulVec,dotProduct,nodeMatrix,high,mul_comm]

/-- Every independent signal and tail vector occurs, hence factors by factors. -/
theorem realise (hn : 2 ≤ n) (hp : 0 ≤ H) (x : Fin n → ℂ)
    (h : Fin (n-1) → ℂ) (b : Box H h) :
    ∃ p : ℂ[X], Allowed n H p ∧ (∀ i : Fin n, p.coeff i.val = x i) ∧
      ∀ i : Fin (n-1), p.coeff (n+i.val) = h i := by
  refine ⟨series x + series h * X^n,⟨?_,?_⟩,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    have l := seriesDegree (show 0 < n by omega) x
    have r := seriesDegree (show 0 < n-1 by omega) h
    apply max_le (by omega) (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow];omega
  · intro j hj
    rw [coeff_add,coeff_mul_X_pow',seriesCoeff,seriesCoeff,ite_eq_left hj,dite_eq_right (by omega),zero_add]
    split
    · exact b _
    simpa using hp
  · intro i
    simp [coeff_mul_X_pow',seriesCoeff,i.isLt]
  intro i
  simp [coeff_mul_X_pow',seriesCoeff,i.isLt]

end Incidence.BilinearTensor.Noisy
