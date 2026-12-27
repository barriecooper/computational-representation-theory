module

public import CRT.Algebraic.Deformation.Lifting.NoisyGrid

/-!
# Product registers, slot caps and the location of noise
Use registers for the actual compiler semantics. Distinguish additive
error before compensation from error on the unscaled products.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open ProductWitnessTangent ProjectiveProductPrograms MELMultivariateArithmetic
variable {n M : ℕ} {r : ℝ}

/-- The original separated witness, with M in both operand rows. -/
def scheme (n M : ℕ) (r : ℝ) :=
  scaledDecomposition (evaluationDecomposition n n r) M

/-- The actual inverse row has constant entry modulus for fixed output. -/
theorem weight_norm (hr : 0 < r) (k j : Fin n) :
    ‖(evaluationDecomposition n n r).weight k j‖ = 1 / (n * r^k.val) := by
  simp [evaluationDecomposition,norm_pow,root_norm,abs_of_pos hr]

/-- Exactly the feasible radii for this program and this scaling. -/
theorem slots (hn : 2 ≤ n) (hm : 1 ≤ M) (hr : 0 < r) (hu : r ≤ 1) :
    slotHeight (scheme n M r).program ≤ M ↔ 1 ≤ n * (M:ℝ)^3 * r^(n-1) := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have mp : 0 < (M : ℝ) := by exact_mod_cast hm
  have iffW (k j : Fin n) : ‖(scheme n M r).weight k j‖ ≤ (M : ℝ) ↔
      1 ≤ n * (M:ℝ)^3 * r^k.val := by
    simp only [scheme,scaledDecomposition,norm_div,weight_norm hr,norm_pow,norm_natCast]
    rw [div_div,div_le_iff₀ (by positivity)]
    ring_nf
  constructor
  · intro h
    let k : Fin n := ⟨n-1,by omega⟩
    apply (iffW k k).mp
    have z := (slotHeight_le_iff _ _).mp h (.inr (k,registerSlot k))
    change ‖linearReadout (r := n+n) ((scheme n M r).weight k) (registerSlot k)‖ ≤ _ at z
    simpa [linearReadout,registerSlot] using z
  intro h
  have bound (j i : Fin n) : ‖(scheme n M r).left j i‖ ≤ (M:ℝ) := by
    simp only [scheme,scaledDecomposition,evaluationDecomposition,norm_mul,norm_pow,
      root_norm,one_pow,mul_one,norm_natCast,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right mp.le (pow_le_one₀ hr.le hu)
  apply Decomposition.slotHeight_le _ _ bound bound
  intro k j
  exact (iffW k j).mpr (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hu (by have := k.isLt;omega)) (by positivity)))

/-- Evaluate every actual register on the concatenated coefficient inputs. -/
theorem registers (r : ℝ) (M : ℕ) (f g : Polynomial ℂ)
    (hf : f.natDegree < n) (hg : g.natDegree < n) (j : Fin n) :
    MvPolynomial.eval (Fin.addCases (fun i : Fin n => f.coeff i.val)
      (fun i : Fin n => g.coeff i.val))
      ((scheme n M r).program.program.registers j) =
      (M:ℂ)^2 * (f*g).eval (grid r j) := by
  have e (p : Polynomial ℂ) (h : p.natDegree < n) :
      ∑ i : Fin n, (M:ℂ) * ((r:ℂ)^i.val * root n^(j.val*i.val)) * p.coeff i.val =
        M * p.eval (grid r j) := by
    rw [Polynomial.eval_eq_sum_range' h,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [grid,mul_pow,pow_mul]
    ring
  simp only [Decomposition.program,separatedProgram_register,leftPolynomial,rightPolynomial,
    map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X,Fin.addCases_left,Fin.addCases_right,
    scheme,scaledDecomposition,evaluationDecomposition,e f hf,e g hg,Polynomial.eval_mul]
  ring

/-- Register perturbations are divided by M squared before decoding. -/
theorem compensate (r : ℝ) (hm : 1 ≤ M) (y e : Fin n → ℂ) (k : Fin n) :
    ∑ j, (scheme n M r).weight k j * ((M:ℂ)^2*y j + e j) =
      decode r (fun j => y j + e j/(M:ℂ)^2) k := by
  have m : (M:ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  apply Finset.sum_congr rfl
  intro j _
  simp only [scheme,scaledDecomposition]
  field_simp

end Incidence.BilinearTensor.Noisy
