module

public import CRT.Algebraic.Observation.PolarCut

/-!
# A two-row test for approximate identity wiring

The sign on the second row is essential. It removes the symmetric pure
blocks and leaves a skew pairing independent of their conditioning.
`skewUpper` bounds that pairing by the polar responses.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure.Monitor
open Matrix Module
variable {n l k : ℕ} {A D J : Sq n} {a b τ r ε : ℝ}

/-- Nonnegative Euclidean length. -/
theorem amp_nn {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ amp x := norm_nonneg _

/-- Cauchy for the bilinear transpose pairing, in the physical metric. -/
theorem pairBound {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    (x ⬝ᵥ y).re ≤ amp x * amp y := by
  apply (Complex.re_le_norm _).trans
  unfold dotProduct
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  rwa [← amp_sq,← amp_sq,Real.sqrt_sq (amp_nn x),Real.sqrt_sq (amp_nn y)] at h

private theorem signSize (x y : Fin n → ℂ) : size x (-y) = size x y := by
  have h : size x (-y)^2 = size x y^2 := by simp [size_sq,energy]
  exact (sq_eq_sq₀ (amp_nn _) (amp_nn _)).mp h

private def test (A D : Sq n) (z w x y : Fin n → ℂ) :=
  Sum.elim z (-w) ⬝ᵥ block A 1 D *ᵥ Sum.elim x y

private theorem test_eq (z w x y : Fin n → ℂ) :
    test A D z w x y = z ⬝ᵥ A *ᵥ x + z ⬝ᵥ y - (w ⬝ᵥ x + w ⬝ᵥ D *ᵥ y) := by
  rw [test,block,fromBlocks_mulVec,transpose_one,one_mulVec,one_mulVec]
  simp [dotProduct,Fintype.sum_sum_type,mul_add,Finset.sum_add_distrib,sub_eq_add_neg]
  exact add_comm _ _

/-- Test the polar matrix with opposite signs on the two output ports.
Symmetry cancels both pure terms exactly. -/
theorem skewUpper (sa : A.IsSymm) (sd : D.IsSymm) (ht : 0 ≤ τ)
    {x y z w : Fin n → ℂ}
    (h : response (block A 1 D) x y ≤ τ * size x y)
    (g : response (block A 1 D) z w ≤ τ * size z w) :
    2 * (z ⬝ᵥ y - w ⬝ᵥ x).re ≤ τ * (size x y ^ 2 + size z w ^ 2) := by
  have eq : test A D z w x y - test A D x y z w = 2 * (z ⬝ᵥ y - w ⬝ᵥ x) := by
    rw [test_eq,test_eq,sa.dotProduct_mulVec_comm (x := x) (y := z),
      sd.dotProduct_mulVec_comm (x := y) (y := w),dotProduct_comm x w,dotProduct_comm y z]
    ring
  have p : (test A D z w x y).re ≤ size z w * (τ * size x y) := by
    apply (pairBound _ _).trans
    rw [show amp (Sum.elim z (-w)) = _ from signSize z w]
    exact mul_le_mul_of_nonneg_left h (amp_nn _)
  have q : -(test A D x y z w).re ≤ size x y * (τ * size z w) := by
    have e := pairBound (Sum.elim x (-y)) (-(block A 1 D *ᵥ Sum.elim z w))
    rw [dotProduct_neg,Complex.neg_re,show amp (Sum.elim x (-y)) = _ from signSize x y,
      show ∀ u : Fin n ⊕ Fin n → ℂ, amp (-u) = amp u from by intro u; simp [amp]] at e
    exact e.trans (mul_le_mul_of_nonneg_left g (amp_nn _))
  have e := congrArg Complex.re eq
  rw [Complex.sub_re,two_mul,Complex.add_re] at e
  linarith [mul_nonneg ht (sq_nonneg (size x y - size z w))]

private theorem self (x : Fin n → ℂ) : (star x ⬝ᵥ x).re = energy x := by
  simp [dotProduct,energy,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply]

/-- Opposite signed responses isolate the skew part of the mixed pairing. -/
theorem cross (t : Rotation J) (x y z w : Fin n → ℂ)
    (e : w + J *ᵥ z = star (J *ᵥ (y + J *ᵥ x))) :
    energy (y + J *ᵥ x) + energy (w + J *ᵥ z) -
      (energy (y - J *ᵥ x) + energy (w - J *ᵥ z)) ≤ 4 * (z ⬝ᵥ y - w ⬝ᵥ x).re := by
  have eq : (w + J *ᵥ z) ⬝ᵥ J *ᵥ (y + J *ᵥ x) -
      (w - J *ᵥ z) ⬝ᵥ J *ᵥ (y - J *ᵥ x) = 2 * (z ⬝ᵥ y - w ⬝ᵥ x) := by
    have o : J *ᵥ z ⬝ᵥ J *ᵥ y = z ⬝ᵥ y := by
      rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,orthogonal t,one_mulVec]
    rw [mulVec_add,mulVec_sub,t.twice]
    simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,dotProduct_neg,o]
    ring
  have g : energy (w + J *ᵥ z) = energy (y + J *ᵥ x) := by
    rw [e,← t.iso (y + J *ᵥ x)]
    simp [energy]
  have d := pairBound (w - J *ᵥ z) (J *ᵥ (y - J *ᵥ x))
  have f := sq_nonneg (amp (w - J *ᵥ z) - amp (J *ᵥ (y - J *ᵥ x)))
  rw [sub_sq,amp_sq,amp_sq] at f
  change energy _ - _ + energy (J *ᵥ _) ≥ 0 at f
  rw [t.iso] at f
  have h := congrArg Complex.re eq
  rw [Complex.sub_re,e,self,t.iso] at h
  rw [two_mul,Complex.add_re] at h
  linarith

end Incidence.Pure.Monitor
