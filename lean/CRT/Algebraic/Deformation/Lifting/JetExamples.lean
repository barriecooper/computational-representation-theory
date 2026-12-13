module

public import CRT.Algebraic.Deformation.Lifting.JetFiltration

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module
noncomputable section

def shiftFour (a b c : ℂ) : Sq 4 :=
  !![0,a,0,0; 0,0,b,0; 0,0,0,c; 0,0,0,0]

def testedProfile (B : Sq 4) (z : ℂ) (i : Fin 4) := jetNullity B z (i.val+1)

private theorem mask_test (B : Sq 4) (z : ℂ) (m : ℕ) (d : Fin 4 → ℂ)
    (h : ∀ v, ((B.toLin' - z • 1)^m) v = 0 ↔ ∀ j, d j * v j = 0) :
    jetNullity B z m = 4 - ∑ i, if d i ≠ 0 then 1 else 0 := by
  classical
  have he : ((B.toLin' - z • 1)^m).ker = (diagonal d).mulVecLin.ker := by
    ext v
    rw [LinearMap.mem_ker,h,LinearMap.mem_ker]
    exact (funext_iff.trans (by simp [mulVecLin,mulVec_diagonal])).symm
  have hd := (diagonal d).mulVecLin.finrank_range_add_finrank_ker
  change (diagonal d).rank + _ = _ at hd
  rw [rank_diagonal,finrank_pi,Fintype.card_fin,Fintype.card_subtype] at hd
  rw [jetNullity_eq,he]
  simp only [ne_eq,Finset.sum_boole]
  rw [Nat.add_comm] at hd
  simpa using (Nat.sub_eq_of_eq_add hd.symm).symm

private theorem shift_test (a b c : ℂ) :
    testedProfile (shiftFour a b c) 0 =
      fun i => 4 - ∑ j, if (![![0,a,b,c],![0,0,a*b,b*c],![0,0,0,a*b*c],![0,0,0,0]]
        : Fin 4 → Fin 4 → ℂ) i j ≠ 0 then 1 else 0 := by
  funext i
  apply mask_test
  intro v
  fin_cases i <;> norm_num [pow_succ',mul_apply_eq_comp,funext_iff,Fin.forall_fin_succ,
    toLin'_apply,mulVec,dotProduct,Fin.sum_univ_succ,shiftFour,mul_assoc] <;> tauto

theorem four_matrix_profiles :
    testedProfile (shiftFour 0 0 0) 0 = ![4,4,4,4] ∧
    testedProfile (shiftFour 1 0 1) 0 = ![2,4,4,4] ∧
    testedProfile (shiftFour 1 1 0) 0 = ![2,3,4,4] ∧
    testedProfile (shiftFour 1 1 1) 0 = ![1,2,3,4] := by
  simp only [shift_test]
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [Fin.sum_univ_succ]

def mixedFour : Sq 4 := !![0,1,0,0; 0,0,0,0; 0,0,1,0; 0,0,0,1]

theorem mixed_matrix_profiles :
    jetNullity mixedFour 0 1 = 1 ∧ jetNullity mixedFour 0 2 = 2 ∧
    jetNullity mixedFour 1 1 = 2 := by
  refine ⟨?_,?_,?_⟩
  · rw [mask_test _ _ _ ![0,1,1,1]]
    · norm_num [Fin.sum_univ_succ]
    · intro v
      norm_num [funext_iff,Fin.forall_fin_succ,toLin'_apply,mulVec,dotProduct,
        Fin.sum_univ_succ,mixedFour]
  · rw [mask_test _ _ _ ![0,0,1,1]]
    · norm_num [Fin.sum_univ_succ]
    · intro v
      norm_num [pow_two,mul_apply_eq_comp,funext_iff,Fin.forall_fin_succ,toLin'_apply,
        mulVec,dotProduct,Fin.sum_univ_succ,mixedFour]
  · rw [mask_test _ _ _ ![1,1,0,0]]
    · norm_num [Fin.sum_univ_succ]
    · intro v
      norm_num [funext_iff,Fin.forall_fin_succ,toLin'_apply,mulVec,dotProduct,
        Fin.sum_univ_succ,mixedFour,sub_eq_zero,Matrix.vecHead,Matrix.vecTail]
      grind

end
end Incidence.BilinearTensor
