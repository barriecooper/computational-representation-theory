module

public import CRT.Algebraic.Deformation.Lifting.PlaneCollision

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

namespace Fork

def P : Sq 4 := diagonal ![1,1,0,0]
def Q : Sq 4 := diagonal ![0,0,1,1]
def X : Sq 4 := single 0 2 1
def Y : Sq 4 := single 0 3 1

def form (a b u v : ℂ) : Sq 4 := a • P + b • Q + u • X + v • Y

theorem split_one : P + Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,Q]

theorem top_rank (a u v : ℂ) : (form a 0 u v).rank ≤ 2 := by
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![1,0;0,1;0,0;0,0]
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![a,0,u,v;0,a,0,0]
  have h : form a 0 u v = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form,P,X,Y,single,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

theorem right_rank (b u v : ℂ) : (form 0 b u v).rank ≤ 2 := by
  let L : Matrix (Fin 4) (Fin 2) ℂ := !![u,v;0,0;b,0;0,b]
  let R : Matrix (Fin 2) (Fin 4) ℂ := !![0,0,1,0;0,0,0,1]
  have h : form 0 b u v = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form,Q,X,Y,single,L,R,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

def slices : Tensor 4 4 3 := ![(1 : Sq 4),X,Y]

theorem contraction (w : Fin 3 → ℂ) :
    mixedContraction slices w = w 0 • (1 : Sq 4) + w 1 • X + w 2 • Y := by
  ext i j
  simp [slices,mixedContraction,Fin.sum_univ_succ,add_assoc]

theorem commute (u v : Fin 3 → ℂ) :
    mixedContraction slices u * mixedContraction slices v =
      mixedContraction slices v * mixedContraction slices u := by
  have hxx : X * X = 0 := by ext; simp [X,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hxy : X * Y = 0 := by ext; simp [X,Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hyx : Y * X = 0 := by ext; simp [X,Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  have hyy : Y * Y = 0 := by ext; simp [Y,Matrix.mul_apply,Fin.sum_univ_succ,single]
  rw [contraction,contraction]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,hxx,hxy,hyx,hyy,smul_zero,add_zero]
  module

theorem lower {t : ℕ} (h : slices ∈ closure (Set.range (@tensorOfOutput 4 4 t 3))) :
    3 ≤ t := by
  apply mixedBorder_budget_ge_outputs _ h
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he (p q : Fin 4) := congrFun hc (p,q)
  fin_cases i
  · simpa [mixedOutputFlattening,slices,Matrix.row,X,Y,single,Fin.sum_univ_succ] using he 0 0
  · simpa [mixedOutputFlattening,slices,Matrix.row,X,Y,single,Fin.sum_univ_succ] using he 0 2
  · simpa [mixedOutputFlattening,slices,Matrix.row,X,Y,single,Fin.sum_univ_succ] using he 0 3

theorem minimum : IsLeast {t | slices ∈ closure (Set.range (@tensorOfOutput 4 4 t 3))} 3 := by
  refine ⟨?_,fun _ h => lower h⟩
  let f : ℂ → Tensor 4 4 3 := fun z => ![(1 : Sq 4),z • P + X,z • Q + Y]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f] <;> fun_prop
  have he : f 0 = slices := by simp [f,slices]
  change slices ∈ closure _
  rw [← he]
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image (dense_compl_singleton 0 0))
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := hz
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨!![z⁻¹,z⁻¹,z⁻¹;1,0,0;0,1,0],![form z 0 1 0,form 0 z 0 1,form 0 0 (-1) (-1)],?_,?_⟩
  · intro i
    fin_cases i
    · exact top_rank _ _ _
    · exact right_rank _ _ _
    · exact top_rank _ _ _
  · intro i p q
    fin_cases i <;> simp [f,form,Fin.sum_univ_succ]
    rw [← split_one,Matrix.add_apply]
    field_simp
    ring

private theorem interpolate (a b z u v w y : ℂ) (ha : a ≠ 0) (hz : z ≠ 0) :
    (show Tensor 4 4 2 from ![form a a u v,form b (b+z) w y]) ∈
      Set.range (@tensorOfOutput 4 4 2 2) := by
  let r := (w-b*(u/a))/z
  let s := (y-b*(v/a))/z
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨!![a,a;b,b+z],![form 1 0 (u/a-r) (v/a-s),form 0 1 r s],?_,?_⟩
  · intro j
    fin_cases j
    · exact top_rank _ _ _
    · exact right_rank _ _ _
  · intro i p q
    fin_cases i <;> simp [form,Fin.sum_univ_two,r,s] <;> field_simp <;> ring

/-- Every two-output restriction passes, including entirely singular ones. -/
theorem pair_border (w : Fin 2 → Fin 3 → ℂ) :
    (fun i => (mixedContraction slices (w i) : Sq 4)) ∈
      closure (Set.range (@tensorOfOutput 4 4 2 2)) := by
  let a (z : ℂ) := if w 0 0 = 0 then z else w 0 0
  let f : ℂ → Tensor 4 4 2 := fun z =>
    ![form (a z) (a z) (w 0 1) (w 0 2),form (w 1 0) (w 1 0 + z) (w 1 1) (w 1 2)]
  have ha : Continuous a := by
    by_cases h : w 0 0 = 0 <;> simp [a,h,continuous_const,continuous_id']
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f,form] <;> fun_prop
  have he : f 0 = fun i => (mixedContraction slices (w i) : Sq 4) := by
    have h : a 0 = w 0 0 := by unfold a; split <;> simp_all
    funext i
    rw [contraction,← split_one,smul_add]
    fin_cases i <;> simp [f,h,form] <;> rfl
  rw [← he]
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image (dense_compl_singleton 0 0))
  rintro _ ⟨z,hz,rfl⟩
  have hn : z ≠ 0 := hz
  exact interpolate (a z) _ _ _ _ _ _ (by unfold a; split <;> assumption) hn

end Fork
end
end Incidence.BilinearTensor
