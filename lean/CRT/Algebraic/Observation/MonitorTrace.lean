module

public import CRT.Algebraic.Observation.MonitorBank

/-!
# Total energy on an orthonormal kernel frame

Uniform control of a ratio and the sum over an orthonormal basis are
different questions. `graphTrace` proves that even the aggregate is
forced on a symmetric graph. The columns need not be coordinate probes.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix
open scoped Matrix
variable {n : ℕ} {J A X Y : Sq n}

/-- The off-diagonal block of the Hermitian graph projector retains
ordinary transpose symmetry even when the graph map is not unitary. -/
theorem covariance (s : A.IsSymm) (g : Y = A * X) (u : Xᴴ * X + Yᴴ * Y = 1) :
    (Y * Xᴴ).IsSymm := by
  subst Y
  let P := 1 + Aᴴ * A
  have h : Xᴴ * P * X = 1 := by
    simpa [P,mul_add,add_mul,conjTranspose_mul,Matrix.mul_assoc] using u
  have e : P * (X * Xᴴ) = 1 := by
    rw [← Matrix.mul_assoc,mul_eq_one_comm,← Matrix.mul_assoc,h]
  have r : (X * Xᴴ)ᵀ * Pᵀ = 1 := by rw [← transpose_mul,e,transpose_one]
  have j : Pᵀ * A = A * P := by
    simp only [P,transpose_add,transpose_one,transpose_mul,
      ← conjTranspose_transpose_eq_transpose_conjTranspose,s.eq,add_mul,mul_add,
      one_mul,mul_one,Matrix.mul_assoc]
  rw [Matrix.mul_assoc]
  change _ᵀ = _
  rw [transpose_mul,s.eq]
  calc
    _ = (X * Xᴴ)ᵀ * A * (P * (X * Xᴴ)) := by rw [e,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc _ A P,← j,← Matrix.mul_assoc _ Pᵀ A,r,one_mul]

private theorem skewTrace (t : Rotation J) (s : A.IsSymm) (g : Y = A * X)
    (u : Xᴴ * X + Yᴴ * Y = 1) : trace ((J * X)ᴴ * Y) = 0 := by
  have m := covariance s g u
  have f : Jᴴᵀ = -Jᴴ := by rw [← conjTranspose_transpose_eq_transpose_conjTranspose,
    t.skew,conjTranspose_neg]
  rw [conjTranspose_mul,trace_mul_cycle,Matrix.mul_assoc]
  have q : trace (Y * (Xᴴ * Jᴴ)) = -trace (Y * (Xᴴ * Jᴴ)) := by
    rw [← Matrix.mul_assoc]
    calc
      _ = trace ((Y * Xᴴ * Jᴴ)ᵀ) := (trace_transpose _).symm
      _ = _ := by rw [transpose_mul,f,m.eq,neg_mul,trace_neg,trace_mul_comm]
  linear_combination (1/2 : ℂ)*q

private theorem totalEnergy (U : Sq n) :
    ((∑ i, energy (U.col i) : ℝ) : ℂ) = trace (Uᴴ * U) := by
  simp [trace,diag,Matrix.mul_apply,energy,Matrix.col,Complex.conj_mul',
    Complex.ofReal_sum]

private theorem traceBalance (t : Rotation J) (s : A.IsSymm) (g : Y = A * X)
    (u : Xᴴ * X + Yᴴ * Y = 1) :
    ∑ i, energy (Y.col i - J *ᵥ X.col i) = ∑ i, energy (Y.col i + J *ᵥ X.col i) := by
  have z := skewTrace t s g u
  have z' : trace (Yᴴ * (J * X)) = 0 := by
    rw [← conjTranspose_conjTranspose (J * X),← conjTranspose_mul,trace_conjTranspose,z,star_zero]
  apply Complex.ofReal_injective
  change ((∑ i, energy ((Y - J * X).col i) : ℝ) : ℂ) =
    ((∑ i, energy ((Y + J * X).col i) : ℝ) : ℂ)
  rw [totalEnergy,totalEnergy]
  rw [conjTranspose_mul] at z
  simp [conjTranspose_sub,conjTranspose_add,mul_sub,sub_mul,mul_add,add_mul,
    trace_add,trace_sub,z,z']

/-- Total weighted squared response on any orthonormal frame of a full
symmetric graph. Each of the n directions contributes a+b on average. -/
theorem graphTrace (t : Rotation J) (s : A.IsSymm) (g : Y = A * X)
    (u : Xᴴ * X + Yᴴ * Y = 1) (a b : ℝ) :
    ∑ i, loss J a b (X.col i) (Y.col i) = n * (a+b) := by
  have en : ∑ i, energy (X.col i) + ∑ i, energy (Y.col i) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,totalEnergy,totalEnergy,← trace_add,u]
    simp
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => split t 1 1 (X.col i) (Y.col i))
  simp only [loss,one_mul,sub_self,zero_mul,add_zero,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum] at sum
  have eq := traceBalance t s g u
  simp only [loss,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination (a+b)/2 * sum + (a-b)/2 * eq + (a+b) * en

end Incidence.Pure.Monitor
