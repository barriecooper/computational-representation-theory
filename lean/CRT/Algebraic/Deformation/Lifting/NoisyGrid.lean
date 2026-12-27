module

public import CRT.Algebraic.Deformation.Lifting.ProductExperiment
public import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication

/-!
# Exact radial aliasing on the compiler grid
Split the polynomial at n and use the existing cyclic root sum.
The decoder includes reversal, division by n and radial rescaling.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Polynomial
variable {n : ℕ} {r : ℝ}

/-- Label j uses the same root as row j of evaluationDecomposition. -/
def grid (r : ℝ) (j : Fin n) : ℂ := r * root n ^ j.val

/-- The unscaled product decoder on arbitrary noisy readings. -/
def decode (r : ℝ) (y : Fin n → ℂ) (k : Fin n) :=
  ∑ j, (evaluationDecomposition n n r).weight k j * y j

/-- Every sample point has the specified radius. -/
theorem radius (hr : 0 < r) (j : Fin n) : ‖grid r j‖ = r := by
  simp [grid,norm_pow,root_norm,abs_of_pos hr]

/-- The high block folds onto the low block at all nodes. -/
theorem wraps (r : ℝ) (j : Fin n) : grid r j ^ n = (r : ℂ)^n := by
  rw [grid,mul_pow,← pow_mul,mul_comm j.val,pow_mul,
    (root_pow_eq_one n n (by have := j.isLt;omega)).mpr dvd_rfl,one_pow,mul_one]

/-- Labelled inverse rows reproduce low monomials by cyclic orthogonality. -/
theorem character (hr : 0 < r) (k l : Fin n) :
    ∑ j : Fin n, (evaluationDecomposition n n r).weight k j * grid r j ^ l.val =
      if l = k then 1 else 0 := by
  have hn : n ≠ 0 := by have := k.isLt;omega
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have t : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have d : n ∣ n-k.val+l.val ↔ l = k := by
    constructor
    · rintro ⟨a,e⟩
      have : a < 2 := by
        by_contra! u
        have := Nat.mul_le_mul_left n u
        omega
      interval_cases a <;> simp at e <;> omega
    rintro rfl
    rw [Nat.sub_add_cancel l.isLt.le]
  have e (j : Fin n) :
      (evaluationDecomposition n n r).weight k j * grid r j ^ l.val =
        (r : ℂ)^l.val / ((n:ℂ)*r^k.val) * (root n ^ (n-k.val+l.val))^j.val := by
    simp only [evaluationDecomposition,grid,mul_pow,← pow_mul]
    rw [mul_comm (n-k.val+l.val),Nat.mul_add,pow_add]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum,root_sum _ _ hn,if_congr d rfl rfl]
  split
  · subst l;field_simp
  ring

/-- Recover one low coefficient plus exactly one possible wrap. -/
theorem aliasing (hr : 0 < r) (p : ℂ[X]) (hp : p.natDegree ≤ 2*n-2)
    (k : Fin n) :
    decode r (fun j => p.eval (grid r j)) k =
      p.coeff k.val + (r:ℂ)^n * p.coeff (n+k.val) := by
  let c := fun l : Fin n => p.coeff l.val + (r:ℂ)^n * p.coeff (n+l.val)
  have e (j : Fin n) : p.eval (grid r j) = ∑ l : Fin n, grid r j ^ l.val * c l := by
    rw [eval_eq_sum_range' (show p.natDegree < n+n by have := k.isLt;omega),Finset.sum_range_add,
      ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [c]
    rw [pow_add,wraps]
    ring
  unfold decode
  simp_rw [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,character hr]
  simp [c]

/-- Separate product aliasing from the transformed measurement error. -/
theorem residual (hr : 0 < r) (p : ℂ[X]) (hp : p.natDegree ≤ 2*n-2)
    (e : Fin n → ℂ) (k : Fin n) :
    decode r (fun j => p.eval (grid r j) + e j) k - p.coeff k.val =
      (r:ℂ)^n * p.coeff (n+k.val) + decode r e k := by
  have h := aliasing hr p hp k
  unfold decode at *
  simp only [mul_add,Finset.sum_add_distrib,h]
  ring

end Incidence.BilinearTensor.Noisy
