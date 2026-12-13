module

public import CRT.Algebraic.Deformation.Lifting.BorderAction
public import CRT.Algebraic.Deformation.Lifting.ForkBlocks

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

namespace ForkEight

def slices : Tensor 8 8 4 :=
  ![block 1 0,block 0 1,block Fork.X 0,block Fork.Y 0]

def base : Fin 4 → ℂ := ![1,1,0,0]

theorem contraction (w : Fin 4 → ℂ) :
    mixedContraction slices w =
      block (mixedContraction Fork.slices ![w 0,w 2,w 3]) (w 1 • (1 : Sq 4)) := by
  have h : mixedContraction slices w =
      w 0 • block 1 0 + w 1 • block 0 1 + w 2 • block Fork.X 0 + w 3 • block Fork.Y 0 := by
    ext i j
    simp [slices,mixedContraction,Fin.sum_univ_succ,add_assoc]
  rw [h,Fork.contraction]
  simp only [block_smul,block_add,smul_zero,add_zero,zero_add]
  rfl

theorem normalized : mixedContraction slices base = 1 := by
  rw [contraction,Fork.contraction]
  simp [base,block_one]

theorem chart_eq : chart base slices = slice slices := by
  funext i
  rw [chart,normalized,inv_one,Matrix.one_mul]

theorem commute (w z : Fin 4 → ℂ) : mixedContraction slices w * mixedContraction slices z =
    mixedContraction slices z * mixedContraction slices w := by
  rw [contraction,contraction,block_mul,block_mul,Fork.commute]
  simp [smul_comm (z 1) (w 1)]

theorem pair_border (w : Fin 2 → Fin 4 → ℂ) :
    (fun i => (mixedContraction slices (w i) : Sq 8)) ∈
      closure (Set.range (@tensorOfOutput 8 8 4 2)) := by
  let u (i : Fin 2) := ![w i 0,w i 2,w i 3]
  have h := pad_border id (fun _ => 1) (fun i => w i 1) _ (Fork.pair_border u)
  have he : (fun i => (mixedContraction slices (w i) : Sq 8)) =
      pad id (fun _ => 1) (fun i => w i 1) (fun i => mixedContraction Fork.slices (u i)) := by
    funext i
    unfold pad
    rw [contraction,one_smul]
    rfl
  rwa [he]

theorem as_pad : slices = pad ![0,0,1,2] ![1,0,1,1] ![0,1,0,0] Fork.slices := by
  funext i
  fin_cases i <;> simp [slices,pad,slice,Fork.slices] <;> rfl

theorem border_five : slices ∈ closure (Set.range (@tensorOfOutput 8 8 5 4)) := by
  rw [as_pad]
  exact pad_border _ _ _ _ Fork.minimum.1

theorem exact_six : slices ∈ Set.range (@tensorOfOutput 8 8 6 4) := by
  rw [as_pad]
  apply pad_exact (t := 4)
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨!![1,1,0,0;0,0,1,0;0,0,0,1],![Fork.P,Fork.Q,Fork.X,Fork.Y],?_,?_⟩
  · intro i
    fin_cases i
    · simpa [Fork.form] using Fork.top_rank 1 0 0
    · simpa [Fork.form] using Fork.right_rank 1 0 0
    · simpa [Fork.form] using Fork.top_rank 0 1 0
    · simpa [Fork.form] using Fork.top_rank 0 0 1
  · intro i x y
    fin_cases i <;> simp [Fork.slices,Fin.sum_univ_succ]
    rw [← Matrix.add_apply,Fork.split_one]

def read : Sq 8 →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun A := ![A 0 0,A 4 4,A 0 2,A 0 3]
  map_add' A B := by funext i; fin_cases i <;> rfl
  map_smul' c A := by funext i; fin_cases i <;> rfl

theorem pivots : columns read (slice slices) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [columns,read,slice,slices,block,Fork.X,Fork.Y,
    Matrix.single,Matrix.one_apply,finSumFinEquiv,Fin.addCases]

theorem tr_second : (slice slices 1).trace = 4 := by
  norm_num [trace,diag,slice,slices,block,finSumFinEquiv,Fin.addCases,Fin.sum_univ_succ]

end ForkEight

end
end Incidence.BilinearTensor
