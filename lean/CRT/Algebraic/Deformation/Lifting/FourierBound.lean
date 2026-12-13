module

public import CRT.Algebraic.Deformation.Lifting.ParallelMultiplication

@[expose] public section

namespace Incidence.BilinearTensor

open ProductWitnessTangent ProjectiveProductPrograms

/-- The Fourier constant is attained as an upper bound at each integer height.
The witness uses n parallel products in the full coefficient box. -/
theorem truncated_fourier_bound (n M : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ M) :
    let ε := (n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))) * (M:ℝ)^(-(3*(n:ℝ)/(n-1 : ℝ)))
    ∃ p : TupleProgram (n+n) n (Fin n), IsParallel p ∧ slotHeight p ≤ M ∧
      dist (encodeTensor n (truncatedTensor n)) (coordinates p) ≤ ε := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : 0 < (M:ℝ) := by linarith
  let L := (n:ℝ) * (M:ℝ)^3
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hm')
  have hl0 : 0 < L := by linarith
  let α := -(1/((n:ℝ)-1))
  have ha : α ≤ 0 := neg_nonpos.mpr (by positivity)
  have hb : 1 ≤ L * (L^α)^(n-1) := by
    rw [← Real.rpow_mul_natCast hl0.le,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
      show α * ((n:ℝ)-1) = -1 by unfold α; field_simp,Real.rpow_neg_one,
      mul_inv_cancel₀ hl0.ne']
  obtain ⟨p,hp,hs,he⟩ := truncated_fourier_parallel n n M (by omega) hm (L^α)
    (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hl ha) hb
  refine ⟨p,isParallel_of_isSeparated p hp,hs,he.trans_eq ?_⟩
  rw [← Real.rpow_mul_natCast hl0.le]
  unfold L
  rw [Real.mul_rpow hn0.le (by positivity),← Real.rpow_natCast_mul hm0.le]
  unfold α
  push_cast
  ring_nf

theorem truncated_unrestricted_fourier_bound (n M : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ M) :
    boundedSlotError M (encodeTensor n (truncatedTensor n)) ≤
      (n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))) * (M:ℝ)^(-(3*(n:ℝ)/(n-1 : ℝ))) := by
  obtain ⟨p,_,hs,he⟩ := truncated_fourier_bound n M hn hm
  exact (boundedSlotError_le_iff _ _ _).mpr ⟨p,hs,he⟩

end Incidence.BilinearTensor
