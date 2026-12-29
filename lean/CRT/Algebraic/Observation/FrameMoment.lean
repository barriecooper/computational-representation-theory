module

public import CRT.Algebraic.Observation.KernelFrames
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Frame control of Schatten moments

Use q = p/2. For q at least one the sum of powered squared lengths on
an orthonormal list is maximized by a complete right singular frame.
The two Jensen estimates used later have different exponent ranges.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Module LinearMap
open scoped InnerProductSpace

variable {n l : ℕ} {q : ℝ}

/-- Sum of the p-th powers of singular values, with p = 2q. -/
def moment (q : ℝ) (A : Sq n) : ℝ :=
  ∑ i : Fin n, ((portMap A).singularValues i ^ 2) ^ q

/-- The column probabilities of an orthonormal frame have row totals
at most one. No completion to a square unitary is needed. -/
theorem rowMass {x : Fin l → Port n} (hx : Orthonormal ℂ x) (i : Fin n) :
    ∑ j, ‖x j i‖^2 ≤ 1 := by
  simpa [EuclideanSpace.inner_single_right] using
    (hx.sum_inner_products_le (s := Finset.univ) (EuclideanSpace.single i (1:ℂ)))

/-- Bessel and convexity for an arbitrary substochastic overlap matrix. -/
theorem weightedMoment (hq : 1 ≤ q) (w : Fin l → Fin n → ℝ) (z : Fin n → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hz : ∀ j, 0 ≤ z j)
    (a : ∀ i, ∑ j, w i j = 1) (b : ∀ j, ∑ i, w i j ≤ 1) :
    ∑ i, (∑ j, w i j * z j)^q ≤ ∑ j, z j ^ q := by
  refine (Finset.sum_le_sum fun i _ => Real.rpow_arith_mean_le_arith_mean_rpow
    Finset.univ (w i) z (fun j _ => hw i j) (a i) (fun j _ => hz j) hq).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (hz j) q) (b j)

/-- Energy in a right singular basis, also for restrictions to a subspace. -/
theorem eigExpansion {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (F : E →ₗ[ℂ] Port n)
    (b : OrthonormalBasis (Fin l) ℂ E)
    (e : ∀ i, F.adjoint (F (b i)) = ((F.singularValues i ^ 2 : ℝ) : ℂ) • b i)
    (x : E) :
    ‖F x‖^2 = ∑ i, ‖⟪x,b i⟫_ℂ‖^2 * (F.singularValues i ^ 2) := by
  apply Complex.ofReal_injective
  have hs : (‖F x‖ : ℂ)^2 = ⟪F x,F x⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F x)).symm
  rw [Complex.ofReal_sum,Complex.ofReal_pow,hs,
    ← adjoint_inner_left,← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjoint_inner_left,← adjoint_inner_right,e,inner_smul_right,
      Complex.ofReal_mul,Complex.ofReal_pow,← inner_conj_symm (b i) x]
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,mul_comm]

/-- Exact basis characterization. In particular a shorter frame still
gives a lower bound on the moment, with multiplicities retained. -/
theorem momentFrame (A : Sq n) (hq : 1 ≤ q) :
    IsGreatest {v : ℝ | ∃ (d : ℕ) (x : Fin d → Port n), Orthonormal ℂ x ∧
      v = ∑ i, (‖portMap A (x i)‖^2)^q} (moment q A) := by
  let F := portMap A
  have hn : finrank ℂ (Port n) = n := by simp [Port]
  let h := F.isSymmetric_adjoint_comp_self
  let b := h.eigenvectorBasis hn
  have e (i : Fin n) : F.adjoint (F (b i)) = ((F.singularValues i ^ 2 : ℝ) : ℂ) • b i := by
    rw [F.sq_singularValues_fin hn]
    exact h.apply_eigenvectorBasis hn i
  constructor
  · refine ⟨n,b,b.orthonormal,Finset.sum_congr rfl fun i _ => ?_⟩
    change _ = (‖F (b i)‖^2)^q
    rw [eigExpansion F b e]
    simp [orthonormal_iff_ite.mp b.orthonormal, apply_ite norm,ite_pow,ite_mul,F]
  · rintro v ⟨d,x,hx,rfl⟩
    simp_rw [eigExpansion (portMap A) b e]
    exact weightedMoment hq (fun i j => ‖⟪x i,b j⟫_ℂ‖^2)
      (fun j => F.singularValues j ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (fun i => by rw [b.sum_sq_norm_inner_left,hx.1 i,one_pow])
      (fun j => by simpa [b.orthonormal.1 j] using
        hx.sum_inner_products_le (s := Finset.univ) (b j))

end Incidence.Pure
