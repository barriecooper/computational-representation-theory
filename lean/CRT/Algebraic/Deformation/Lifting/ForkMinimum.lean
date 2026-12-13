module

public import CRT.Algebraic.Deformation.Lifting.JointPencil
public import CRT.Algebraic.Deformation.Lifting.ForkObstruction

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

namespace ForkEight

def triple : Tensor 8 8 3 := ![slice slices 0 + slice slices 1,slice slices 2,slice slices 3]

theorem triple_unit (x y : ℂ) : IsUnit (mixedContraction triple ![1,x,y]).det := by
  have he : mixedContraction triple ![1,x,y] = mixedContraction slices ![1,1,x,y] := by
    ext i j
    simp [mixedContraction,triple,slice,Fin.sum_univ_succ]
    exact add_assoc _ _ _
  have hl : law ![1,1,x,y] ![1,1,-x,-y] = base := by
    funext i
    fin_cases i <;> simp [base,law]
  have hh := multiplication ![1,1,x,y] ![1,1,-x,-y]
  rw [hl,normalized] at hh
  rw [he]
  apply (isUnit_iff_ne_zero).mpr
  have hdet := congrArg Matrix.det hh
  rw [det_mul,det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

theorem restrict_triple (h : slices ∈ Set.range (@tensorOfOutput 8 8 t 4)) :
    triple ∈ Set.range (@tensorOfOutput 8 8 t 3) := by
  obtain ⟨c,M,hr,he⟩ := (actual_mixed_iff_rank_two _).mp h
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![c 0 + c 1,c 2,c 3],M,hr,?_⟩
  intro i x y
  fin_cases i
  · change slices 0 x y + slices 1 x y = ∑ j, (c 0 + c 1) j * M j x y
    simp [he,add_mul,Finset.sum_add_distrib]
  · exact he 2 x y
  · exact he 3 x y

theorem exact_lower (h : slices ∈ Set.range (@tensorOfOutput 8 8 t 4)) : 6 ≤ t := by
  have hp (i j) : columns read (slice slices) i j = (1 : Sq 4) i j := by rw [pivots]
  have hr := two_pivot_lower triple 0 2 0 3
    ((hp 2 2).trans (by simp)) ((hp 3 3).trans (by simp)) ((hp 2 3).trans (by simp))
    triple_unit (restrict_triple h)
  omega

theorem exact_minimum : IsLeast {t | slices ∈ Set.range (@tensorOfOutput 8 8 t 4)} 6 :=
  ⟨exact_six,fun _ h => exact_lower h⟩

theorem first_bound (a : Fin 4 → ℂ) (ha : a 1 = 0) : (mixedContraction slices a).rank ≤ 4 := by
  rw [contraction,ha,zero_smul]
  exact (block_left _).trans (rank_le_width _)

theorem nil_bound (a : Fin 4 → ℂ) (ha : a 1 = 0) (hb : a 0 = 0) :
    (mixedContraction slices a).rank ≤ 1 := by
  rw [contraction,ha,zero_smul]
  apply (block_left _).trans
  let L : Matrix (Fin 4) (Fin 1) ℂ := fun i _ => if i = 0 then 1 else 0
  let R : Matrix (Fin 1) (Fin 4) ℂ := fun _ => ![0,0,a 2,a 3]
  have h : mixedContraction Fork.slices ![a 0,a 2,a 3] = L * R := by
    rw [Fork.contraction,hb]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fork.X,Fork.Y,L,R,single]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

theorem flag : IntrinsicFlag slices 4 := by
  apply (flag_iff_intrinsic _ _).mp
  let v := EuclideanSpace.basisFun (Fin 4) ℂ
  let e := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
  refine ⟨v ∘ e,v.orthonormal.comp e e.injective,fun s hs a => ?_⟩
  interval_cases s
  · exact (rank_le_width _).trans (by decide)
  · apply (first_bound _ _).trans (by decide)
    simp [flagCoefficients,v,e,Fin.sum_univ_succ,Equiv.swap_apply_def]
  · apply (nil_bound _ _ _).trans (by decide) <;>
      simp [flagCoefficients,v,e,Fin.sum_univ_succ,Equiv.swap_apply_def]
  · apply (nil_bound _ _ _).trans (by decide) <;>
      simp [flagCoefficients,v,e,Equiv.swap_apply_def]
  · have hz : flagCoefficients (v ∘ e) 4 a = 0 := by ext; simp [flagCoefficients]
    rw [hz]
    have he : mixedContraction slices 0 = 0 := by ext; simp [mixedContraction]
    simp [he]

end ForkEight

end
end Incidence.BilinearTensor
