module

public import CRT.Algebraic.Deformation.Lifting.BranchPotential

/-!
# A common diagonal deformation
The inverse parameter acts on the left with positive sign. Its commutator
with a diagonal reads source minus sink on every edge, independently of degree.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

variable (G : Diagram t m)

/-- All arrows at unit weight plus the identity, with parameter a. -/
def move (a : ℂ) := (1 : Sq t) + a • arrows G 1

/-- Opposite parameters give inverse changes of basis. -/
theorem undo (a : ℂ) : move G a * move G (-a) = 1 := by
  simp [move,Matrix.add_mul,Matrix.mul_add,annihilate]

/-- The sign convention comes from action on columns. -/
theorem commutator (p : Fin t → ℂ) :
    arrows G 1 * diagonal p - diagonal p * arrows G 1 = arrows G (diff G p) := by
  ext i j
  rw [Matrix.sub_apply,mul_diagonal,diagonal_mul]
  by_cases h : ∃ e, G.dst e = i ∧ G.src e = j
  · obtain ⟨e,rfl,rfl⟩ := h
    rw [readEdge,readEdge,Pi.one_apply,one_mul,mul_one]
    rfl
  have w (x) : arrows G x i j = 0 := by
    by_contra z
    obtain ⟨e,r,s,_⟩ := locate G z
    exact h ⟨e,r,s⟩
  simp [w]

/-- Even with arbitrary intermediate vertex weights no two arrows compose. -/
theorem sandwich (p : Fin t → ℂ) :
    arrows G 1 * diagonal p * arrows G 1 = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [mul_diagonal]
  by_contra h
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp h
  obtain ⟨e,_,u,_⟩ := locate G (mul_ne_zero_iff.mp l).1
  obtain ⟨f,v,_,_⟩ := locate G r
  exact G.apart e f (u.trans v.symm)

private theorem conjugate (a : ℂ) (p : Fin t → ℂ) :
    move G a * diagonal p * move G (-a) =
      diagonal p + a • arrows G (diff G p) := by
  rw [← commutator]
  simp only [move,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.smul_mul,sandwich,smul_zero,smul_sub]
  simp only [neg_smul]
  abel

/-- Eigenvalues of a slice with scalar d and primitive p. -/
def spectrum (z d : ℂ) (p : Fin t → ℂ) := d • (1 : Fin t → ℂ) + z • p

/-- Exact conjugation at every nonzero parameter, using one basis for all slices. -/
theorem diagonalForm (z : ℂ) (hz : z ≠ 0) (d : ℂ) (p : Fin t → ℂ) :
    move G z⁻¹ * diagonal (spectrum z d p) * move G (-z⁻¹) =
      d • (1 : Sq t) + arrows G (diff G p) + z • diagonal p := by
  unfold spectrum
  have a : diagonal (d • (1 : Fin t → ℂ) + z • p) =
      diagonal (d • (1 : Fin t → ℂ)) + diagonal (z • p) := (diagonal_add _ _).symm
  rw [a,diagonal_smul,diagonal_smul,diagonal_one',Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
    undo,Matrix.smul_mul,conjugate,smul_add,smul_inv_smul₀ hz]
  abel

end Incidence.BilinearTensor.Branch
