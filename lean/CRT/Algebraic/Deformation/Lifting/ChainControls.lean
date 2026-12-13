module

public import CRT.Algebraic.Deformation.Lifting.ExactPencil
public import CRT.Algebraic.Deformation.Lifting.ChainRestrictions

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix MvPolynomial
noncomputable section

theorem chainSlices_flattening_ranks :
    (show Matrix (Fin 3) (Fin 6 × Fin 6) ℂ from
      fun a ij => chainSlices a ij.1 ij.2).rank = 3 ∧
    (show Matrix (Fin 6) (Fin 3 × Fin 6) ℂ from
      fun i aj => chainSlices aj.1 i aj.2).rank = 6 ∧
    (show Matrix (Fin 6) (Fin 3 × Fin 6) ℂ from
      fun j ai => chainSlices ai.1 ai.2 j).rank = 6 := by
  let A : Matrix (Fin 3) (Fin 6 × Fin 6) ℂ := fun a ij => chainSlices a ij.1 ij.2
  let L : Matrix (Fin 6) (Fin 3 × Fin 6) ℂ := fun i aj => chainSlices aj.1 i aj.2
  let R : Matrix (Fin 6) (Fin 3 × Fin 6) ℂ := fun j ai => chainSlices ai.1 ai.2 j
  let cols : Fin 3 → Fin 6 × Fin 6 := ![(0,0),(0,1),(1,2)]
  have ha : A.submatrix id cols = 1 := by
    ext i j
    change A i (cols j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, cols, chainSlices, Matrix.single, Matrix.one_apply]
  have hl : L.submatrix id (fun j => (0,j)) = 1 := by
    ext i j
    rfl
  have hr : R.submatrix id (fun i => (0,i)) = 1 := by
    ext i j
    change (1 : Matrix (Fin 6) (Fin 6) ℂ) j i = (1 : Matrix (Fin 6) (Fin 6) ℂ) i j
    simp [Matrix.one_apply, eq_comm]
  refine ⟨le_antisymm (by simpa using Matrix.rank_le_card_height A) ?_,
    le_antisymm (by simpa using Matrix.rank_le_card_height L) ?_,
    le_antisymm (by simpa using Matrix.rank_le_card_height R) ?_⟩
  · simpa [ha] using Matrix.rank_submatrix_le A id cols
  · simpa [hl] using Matrix.rank_submatrix_le L id (fun j => (0,j))
  · simpa [hr] using Matrix.rank_submatrix_le R id (fun i => (0,i))

private theorem chain_nil_rank (a : Fin 3 → ℂ) (ha : a 0 = 0) :
    (mixedContraction chainSlices a).rank ≤ 2 := by
  let L : Matrix (Fin 6) (Fin 2) ℂ := fun i => ![if i = 0 then a 1 else 0,if i = 1 then a 2 else 0]
  let R : Matrix (Fin 2) (Fin 6) ℂ := ![fun j => if j = 1 then 1 else 0,fun j => if j = 2 then 1 else 0]
  have he : mixedContraction chainSlices a = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [mixedContraction,chainSlices,Fin.sum_univ_succ,ha,single,L,R]
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

theorem chain_flag : IntrinsicFlag chainSlices 3 := by
  apply (flag_iff_intrinsic _ _).mp
  let v := EuclideanSpace.basisFun (Fin 3) ℂ
  let e := Equiv.swap (0 : Fin 3) 2
  refine ⟨v ∘ e,v.orthonormal.comp e e.injective,fun s hs a => ?_⟩
  interval_cases s
  · exact (rank_le_width _).trans (by decide)
  · apply (chain_nil_rank _ _).trans (by decide)
    simp [flagCoefficients,v,e,Fin.sum_univ_succ,Equiv.swap_apply_def]
  · apply chain_nil_rank
    simp [flagCoefficients,v,e,Equiv.swap_apply_def]
  · have hz : flagCoefficients (v ∘ e) 3 a = 0 := by ext; simp [flagCoefficients]
    rw [hz]
    have he : mixedContraction chainSlices 0 = 0 := by ext; simp [mixedContraction]
    simp [he]

abbrev ChainRing := MvPolynomial (Fin 3) ℂ

def chainNil : Matrix (Fin 6) (Fin 6) ChainRing :=
  single 0 1 (X 1) + single 1 2 (X 2)

def chainMatrix : Matrix (Fin 6) (Fin 6) ChainRing := (X 0 : ChainRing) • (1 : Matrix (Fin 6) (Fin 6) ChainRing) + chainNil

theorem chain_eval (a : Fin 3 → ℂ) :
    (eval a).mapMatrix chainMatrix = mixedContraction chainSlices a := by
  ext i j
  change eval a (chainMatrix i j) = _
  fin_cases i <;> fin_cases j <;> simp [chainMatrix,chainNil,mixedContraction,chainSlices,
    Fin.sum_univ_succ,single]

theorem chain_cube : chainNil ^ 3 = 0 := by
  have hs : chainNil * chainNil = single 0 2 (X 1 * X 2) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [chainNil,single,Fin.sum_univ_succ]
    split_ifs <;> simp_all
  rw [pow_succ,pow_two,hs]
  ext i j
  rw [Matrix.mul_apply]
  simp [chainNil,single,Fin.sum_univ_succ]

theorem chain_square : chainMatrix.det = (X 0 ^ 3)^2 := by
  rw [det_of_isUpperTriangular]
  · have he (i) : chainMatrix i i = X 0 := by
      fin_cases i <;> simp [chainMatrix,chainNil,single]
    simp [he,← pow_mul]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [chainMatrix,chainNil,single]

theorem chain_common_divisor (i j : Fin 6) : X 0 ^ 3 ∣ chainMatrix.adjugate i j := by
  let x : ChainRing := X 0
  let Q := x^2 • (1 : Matrix (Fin 6) (Fin 6) ChainRing) - x • chainNil + chainNil^2
  have he : chainMatrix * Q = x^3 • (1 : Matrix (Fin 6) (Fin 6) ChainRing) := by
    unfold Q chainMatrix x
    rw [add_mul,Matrix.smul_mul,one_mul,mul_add,mul_sub,Matrix.mul_smul,Matrix.mul_smul,
      mul_one,← pow_succ',chain_cube,add_zero,smul_add,smul_sub,smul_smul,smul_smul]
    rw [pow_two chainNil]
    module
  have hm := congrArg (fun A => chainMatrix.adjugate * A) he
  rw [← Matrix.mul_assoc,adjugate_mul,chain_square,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,mul_one,pow_two,mul_smul] at hm
  have hn : x^3 ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  exact ⟨Q i j,mul_left_cancel₀ hn (congrArg (fun A => A i j) hm.symm)⟩

end
end Incidence.BilinearTensor

namespace Incidence.BilinearTensor
open ProductWitnessTangent ProjectiveProductPrograms in
theorem chain_border_lower {t : ℕ}
    (h : chainSlices ∈ closure (Set.range (@tensorOfOutput 6 6 t 3))) : 4 ≤ t := by
  have hl := regular_budget_lower (t := 3) chainSlices ![1,0,0]
    (by rw [chain_invertible]; exact isUnit_one) h
  by_contra! ht
  obtain rfl : t = 3 := by omega
  exact chain_not_border_three h
end Incidence.BilinearTensor
