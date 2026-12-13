module

public import CRT.Algebraic.Deformation.Lifting.CommutingFork

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

namespace ForkEight

def block (A B : Sq 4) : Sq 8 :=
  (fromBlocks A 0 0 B).submatrix (@finSumFinEquiv 4 4).symm (@finSumFinEquiv 4 4).symm

theorem block_mul (A B C D : Sq 4) :
    block A B * block C D = block (A*C) (B*D) := by
  simp [block,submatrix_mul_equiv,fromBlocks_multiply]

theorem block_add (A B C D : Sq 4) :
    block A B + block C D = block (A+C) (B+D) := by
  unfold block
  exact congrArg (fun M : Matrix (Double 4) (Double 4) ℂ => M.submatrix (@finSumFinEquiv 4 4).symm (@finSumFinEquiv 4 4).symm) (by rw [fromBlocks_add,add_zero] : fromBlocks A (0 : Sq 4) 0 B + fromBlocks C 0 0 D = fromBlocks (A+C) 0 0 (B+D))

theorem block_smul (r : ℂ) (A B : Sq 4) : r • block A B = block (r • A) (r • B) := by
  unfold block
  exact congrArg (fun M : Matrix (Double 4) (Double 4) ℂ => M.submatrix (@finSumFinEquiv 4 4).symm (@finSumFinEquiv 4 4).symm) (by rw [fromBlocks_smul,smul_zero] : r • fromBlocks A (0 : Sq 4) 0 B = fromBlocks (r • A) 0 0 (r • B))

theorem block_one : block 1 1 = 1 := by
  unfold block
  rw [fromBlocks_one,submatrix_one_equiv]

theorem block_zero : block 0 0 = 0 := by simp [block]

theorem block_left (A : Sq 4) : (block A 0).rank ≤ A.rank := by
  let L : Matrix (Double 4) (Fin 4) ℂ := Matrix.of fun i j => Sum.elim (fun r => (1 : Sq 4) r j) (fun _ => 0) i
  have h : fromBlocks A (0 : Sq 4) 0 0 = L * A * L.transpose := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,L,Function.swap,Matrix.one_apply,ite_mul,mul_ite]
  unfold block
  rw [rank_submatrix,h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem block_right (A : Sq 4) : (block 0 A).rank ≤ A.rank := by
  let L : Matrix (Double 4) (Fin 4) ℂ := Matrix.of fun i j => Sum.elim (fun _ => 0) (fun r => (1 : Sq 4) r j) i
  have h : fromBlocks (0 : Sq 4) 0 0 A = L * A * L.transpose := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,L,Function.swap,Matrix.one_apply,ite_mul,mul_ite]
  unfold block
  rw [rank_submatrix,h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def left : Sq 4 →ₗ[ℂ] Sq 8 where
  toFun A := block A 0
  map_add' A B := by rw [block_add,add_zero]
  map_smul' r A := by simp [block_smul]

def pad {l : ℕ} (j : Fin l → Fin k) (a b : Fin l → ℂ) (T : Tensor 4 4 k) :
    Tensor 8 8 l := fun i => block (a i • slice T (j i)) (b i • (1 : Sq 4))

theorem pad_exact {l : ℕ} (j : Fin l → Fin k) (a b : Fin l → ℂ) (T : Tensor 4 4 k)
    (ht : T ∈ Set.range (@tensorOfOutput 4 4 t k)) :
    pad j a b T ∈ Set.range (@tensorOfOutput 8 8 (t+2) l) := by
  obtain ⟨c,M,hr,he⟩ := (actual_mixed_iff_rank_two _).mp ht
  have h (i) : slice T i = ∑ s, c i s • M s := by
    ext x y
    simp [slice,he,Matrix.sum_apply]
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨fun i => Fin.append (fun s => a i * c (j i) s) (fun _ => b i),
    Fin.append (fun s => left (M s)) ![block 0 Fork.P,block 0 Fork.Q],?_,?_⟩
  · intro i
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i
    · rw [Fin.append_left]; exact (block_left _).trans (hr s)
    · rw [Fin.append_right]
      fin_cases s
      · apply (block_right Fork.P).trans
        simpa [Fork.form] using Fork.top_rank 1 0 0
      · apply (block_right Fork.Q).trans
        simpa [Fork.form] using Fork.right_rank 1 0 0
  · intro i x y
    rw [Fin.sum_univ_add,Fin.sum_univ_two]
    simp only [Fin.append_left,Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one]
    have hh : block (a i • slice T (j i)) (b i • (1 : Sq 4)) =
        (∑ s, (a i * c (j i) s) • left (M s)) + (b i • block 0 Fork.P + b i • block 0 Fork.Q) := by
      rw [← smul_add,block_add,Fork.split_one,zero_add,block_smul,smul_zero,h,
        Finset.smul_sum]
      simp only [mul_smul,← map_smul,← map_sum]
      change _ = block _ 0 + _
      rw [block_add,add_zero,zero_add]
    change block _ _ x y = _
    rw [hh,Matrix.add_apply,Matrix.add_apply,Matrix.sum_apply]
    simp

theorem pad_border {l : ℕ} (j : Fin l → Fin k) (a b : Fin l → ℂ) (T : Tensor 4 4 k)
    (ht : T ∈ closure (Set.range (@tensorOfOutput 4 4 t k))) :
    pad j a b T ∈ closure (Set.range (@tensorOfOutput 8 8 (t+2) l)) := by
  have hc : Continuous (pad j a b) := by
    apply continuous_pi
    intro i
    have h (S : Tensor 4 4 k) : pad j a b S i =
        left (a i • slice S (j i)) + block 0 (b i • (1 : Sq 4)) := by
      change block _ _ = block _ 0 + _
      rw [block_add,add_zero,zero_add]
    simp_rw [h]
    exact (left.continuous_of_finiteDimensional.comp
      ((continuous_const (y := a i)).smul (show Continuous (fun S : Tensor 4 4 k => slice S (j i)) from continuous_apply _))).add continuous_const
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image ht)
  rintro _ ⟨S,hS,rfl⟩
  exact pad_exact _ _ _ _ hS

end ForkEight

end
end Incidence.BilinearTensor
