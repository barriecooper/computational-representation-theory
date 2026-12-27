module

public import CRT.Algebraic.Deformation.Lifting.GridNoise

/-!
# Sharp row supports
A sharp support bounds every input and attains the nonnegative real endpoint.
Use boxSharp or ballSharp to supply either uncertainty block.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate

variable {n : ℕ}

/-- Magnitude bound with a real extremiser, including the zero row. -/
structure Sharp (E : (Fin n → ℂ) → Prop) (a : Fin n → ℂ) (s : ℝ) : Prop where
  /-- Uniform estimate on the complex linear functional. -/
  bound : ∀ x, E x → ‖a ⬝ᵥ x‖ ≤ s
  /-- The support point has phase zero. -/
  hit : ∃ x, E x ∧ a ⬝ᵥ x = (s:ℂ)

/-- Independent caps on complex entries. -/
def Caps (b : Fin n → ℝ) (x : Fin n → ℂ) := ∀ i, ‖x i‖ ≤ b i

/-- Support of a coordinate box. -/
def boxCost (b : Fin n → ℝ) (a : Fin n → ℂ) := ∑ i, ‖a i‖ * b i

/-- Independent phases attain the sum of absolute contributions. -/
theorem boxSharp {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (a : Fin n → ℂ) :
    Sharp (Caps b) a (boxCost b a) := by
  constructor
  · intro x hx
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  refine ⟨fun i => conj (a i) * b i / ‖a i‖,?_,?_⟩
  · intro i
    by_cases h : a i = 0
    · simpa [h] using hb i
    simp only [norm_div,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hb i),abs_of_nonneg (norm_nonneg _)]
    have p := norm_pos_iff.mpr h
    field_simp
    simp
  unfold dotProduct boxCost
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = 0
  · simp [h]
  rw [← mul_div_assoc,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  have p := norm_pos_iff.mpr h
  field_simp

/-- Euclidean row length times total budget. -/
def ballCost (Δ : ℝ) (a : Fin n → ℂ) := Δ * Real.sqrt (∑ i, ‖a i‖^2)

/-- The conjugate row attains the Cauchy–Schwarz bound. -/
theorem ballSharp {Δ : ℝ} (hd : 0 ≤ Δ) (a : Fin n → ℂ) :
    Sharp (Ball Δ) a (ballCost Δ a) := by
  let t := Real.sqrt (∑ i, ‖a i‖^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have eq : t^2 = ∑ i, ‖a i‖^2 := Real.sq_sqrt (by positivity)
  constructor
  · intro x hx
    apply (norm_sum_le _ _).trans
    simp_rw [norm_mul]
    change _ ≤ Δ*t
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_comm (Δ^2),eq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))
  by_cases h : t = 0
  · refine ⟨0,by simp [Ball,sq_nonneg],?_⟩
    change _ = ((Δ*t:ℝ):ℂ)
    simp [h]
  have p := ht.lt_of_ne (Ne.symm h)
  refine ⟨fun i => conj (a i) * ((Δ/t:ℝ):ℂ),?_,?_⟩
  · unfold Ball
    simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hd ht),mul_pow,← Finset.sum_mul,← eq]
    field_simp
    simp
  change ∑ i, a i * (conj (a i) * _) = ((Δ*t:ℝ):ℂ)
  simp only [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Finset.sum_mul,
    ← Complex.ofReal_sum,← eq,← Complex.ofReal_mul]
  congr 1
  field_simp

end Incidence.BilinearTensor.Noisy
