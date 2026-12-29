module

public import CRT.Algebraic.Observation.Coupling

/-!
# Realizing the optimal pairing

A common stripe on the two pure ports has a diagonal Gram matrix.
`balancedFits` certifies its product count and `balancedEnergy` gives
its complete quadratic energy profile, including the zero directions.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Matrix
variable {n k h : ℕ} {s : Fin n → ℝ}

/-- Balance each reversed pair separately using its geometric mean. -/
def balanced (h : ℕ) (s : Fin n → ℝ) : Sq n :=
  stripe h fun i => (Real.sqrt (s i * s (flipAt h i)) : ℂ)

private theorem weight (p : ∀ i, 0 < s i) (h : ℕ) (i : Fin n) :
    ‖(Real.sqrt (s i * s (flipAt h i)) : ℂ)‖^2 = s i * s (flipAt h i) := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (mul_nonneg (p i).le (p _).le)]

/-- The balanced table is symmetric, with a zero prefix. -/
theorem balancedSym (h : ℕ) (s : Fin n → ℝ) : (balanced h s).IsSymm := by
  apply stripeSym
  intro i
  rw [flips h i,mul_comm]

/-- For every input the squared output norm sees only the diagonal
of the input energies, weighted by the corresponding opposite products. -/
theorem balancedEnergy (p : ∀ i, 0 < s i) (h : ℕ) (x : Fin n → ℂ) :
    energy (balanced h s *ᵥ x) = ∑ i : Fin n, ‖x i‖^2 *
      (if h ≤ i.val then s i * s (flipAt h i) else 0) := by
  let e : Fin n ≃ Fin n := ⟨flipAt h,flipAt h,flips h,flips h⟩
  unfold energy
  rw [← Equiv.sum_comp e (fun i => ‖x i‖^2 * (if h ≤ i.val then s i * s (flipAt h i) else 0))]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ‖x (flipAt h i)‖^2 *
    (if h ≤ (flipAt h i).val then s (flipAt h i) * s (flipAt h (flipAt h i)) else 0)
  by_cases z : i.val < h
  · simp [balanced,stripe,mulVec,dotProduct,z,flipAt,not_le.mpr z]
  simp only [balanced,stripe,mulVec,dotProduct,Matrix.of_apply,ite_eq_right z,
    ite_eq_left (tail (not_lt.mp z)).1,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ↓reduceIte,norm_mul,mul_pow,weight p,flips h i]
  ring

/-- Frobenius energy of either port is exactly the opposite cost. -/
theorem balancedSum (p : ∀ i, 0 < s i) (h : ℕ) :
    (∑ i, ∑ j, ‖balanced h s i j‖ ^ 2) = pairSum h s := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases z : i.val < h
  · simp [balanced,stripe,z,not_le.mpr z]
  simp [balanced,stripe,z,not_lt.mp z,apply_ite norm,ite_pow,Real.sq_sqrt (mul_nonneg (p i).le (p (flipAt h i)).le)]

/-- The two identical balanced ports can coexist in a single rank
budget. The row dependence uses the transpose of the mixed table. -/
theorem balancedFits (p : ∀ i, 0 < s i) (q : h ≤ n) (eq : n+h = 2*k) :
    Fits (balanced h s) (spectrum s) (balanced h s) k := by
  refine ⟨balancedSym h s,balancedSym h s,?_⟩
  rw [← eq]
  apply rowLimit _ q
  intro i l
  let a : ℂ := Real.sqrt (s i * s (flipAt h i))
  have u : a ≠ 0 := by unfold a; exact_mod_cast (Real.sqrt_pos.2 (mul_pos (p i) (p (flipAt h i)))).ne'
  have w : a^2 = (s i : ℂ) * s (flipAt h i) := by
    unfold a
    norm_cast
    exact Real.sq_sqrt (mul_nonneg (p i).le (p _).le)
  refine ⟨(s i : ℂ)/a,?_⟩
  funext j
  rcases j with j|j
  · by_cases z : i = j
    · subst j
      simp only [Matrix.row,block,fromBlocks_apply₂₁,fromBlocks_apply₁₁,spectrum,transpose_apply,
        diagonal_apply_eq,Pi.smul_apply,smul_eq_mul,balanced,stripe,Matrix.of_apply,
        ite_eq_right (not_lt.mpr (tail l).1),flips h i,↓reduceIte]
      rw [mul_comm (s (flipAt h i)),div_mul_cancel₀ _ u]
    simp [Matrix.row,block,balanced,stripe,spectrum,flips h i,z]
  by_cases z : flipAt h i = j
  · subst j
    simp only [Matrix.row,block,fromBlocks_apply₂₂,fromBlocks_apply₁₂,spectrum,
      diagonal_apply_eq,Pi.smul_apply,smul_eq_mul,balanced,stripe,Matrix.of_apply,
      ite_eq_right (not_lt.mpr l),↓reduceIte]
    change a = (s i : ℂ)/a * s (flipAt h i)
    field_simp
    exact w
  simp [Matrix.row,block,balanced,stripe,spectrum,z]

end Incidence.Pure
