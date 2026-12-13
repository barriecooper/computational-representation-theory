module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Right division, with coefficients on the left even for a noncommutative ring. -/
theorem right_remainder {R : Type} [Ring R] (b : R) (p : R[X]) :
    ∃ q : R[X], p = q * (X - C b) + C (p.eval b) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v, ?_⟩
    rw [eval_add,map_add,add_mul,add_add_add_comm,← hu,← hv]
  | monomial n a ih =>
    obtain ⟨q,hq⟩ := ih
    let p := C a * X ^ n
    refine ⟨p + q * C b, ?_⟩
    rw [pow_succ,← mul_assoc,eval_mul_X,map_mul]
    change p * X = (p + q * C b) * (X - C b) + C (p.eval b) * C b
    rw [add_mul,mul_assoc q,show C b * (X - C b) = (X - C b) * C b by
      rw [mul_sub,sub_mul,X_mul],← mul_assoc q,add_assoc,← add_mul,← hq,mul_sub,
      sub_add_cancel]

theorem annihilator_factor (B : Matrix ι ι K) (h : K[X]) :
    aeval B h = 0 ↔ ∃ G : Matrix ι ι K[X], G * charmatrix B = h • (1 : Matrix ι ι K[X]) := by
  constructor
  · intro hz
    obtain ⟨q,hq⟩ := right_remainder B (matPolyEquiv (h • (1 : Matrix ι ι K[X])))
    rw [matPolyEquiv_smul_one,eval_map] at hq
    change _ = _ + C (aeval B h) at hq
    rw [hz,map_zero,add_zero] at hq
    refine ⟨matPolyEquiv.symm q, matPolyEquiv.injective ?_⟩
    rw [map_mul,matPolyEquiv_charmatrix,AlgEquiv.apply_symm_apply,matPolyEquiv_smul_one,hq]
  · rintro ⟨G,hG⟩
    apply_fun matPolyEquiv at hG
    rw [map_mul,matPolyEquiv_charmatrix,matPolyEquiv_smul_one] at hG
    apply_fun fun p => p.eval B at hG
    rw [eval_mul_X_sub_C,eval_map] at hG
    exact hG.symm

theorem adjugate_criterion (B : Matrix ι ι K) (h : K[X]) (hs : B.charpoly = h^2) :
    aeval B h = 0 ↔ ∀ i j, h ∣ (charmatrix B).adjugate i j := by
  have hn : h ≠ 0 := fun e => B.charpoly_monic.ne_zero (by rw [hs,e]; simp)
  rw [annihilator_factor]
  constructor
  · rintro ⟨G,hG⟩ i j
    have he := congrArg (fun A => A * (charmatrix B).adjugate) hG
    rw [mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
      ← Matrix.charpoly,hs,pow_two,mul_smul] at he
    exact ⟨G i j, mul_left_cancel₀ hn (congrArg (fun A => A i j) he.symm)⟩
  · intro hd
    choose G hG using hd
    let A : Matrix ι ι K[X] := Matrix.of G
    have he : (charmatrix B).adjugate = h • A := Matrix.ext hG
    have hm := adjugate_mul (charmatrix B)
    rw [he,Matrix.smul_mul,← Matrix.charpoly,hs,pow_two,mul_smul] at hm
    exact ⟨A, Matrix.ext fun i j => mul_left_cancel₀ hn (congrArg (fun T => T i j) hm)⟩

end Incidence.BilinearTensor
