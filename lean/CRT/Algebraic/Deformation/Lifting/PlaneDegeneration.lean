module

public import CRT.Algebraic.Deformation.Lifting.PlaneQuotient

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix ProductWitnessTangent ProjectiveProductPrograms
noncomputable section

variable {m n t : ℕ}

/-- Exact normalized generators before compilation, with a fixed identity slice. -/
def planeImage (n t : ℕ) : Set (Sq n) :=
  {B | ∃ (P : Fin t → Sq n) (z : Fin t → ℂ), (∀ i, (P i).rank ≤ 2) ∧
    ∑ i, P i = 1 ∧ ∑ i, z i • P i = B}

theorem planeImage_exact {B : Sq n} (h : B ∈ planeImage n t) :
    planePair 1 B ∈ Set.range (@tensorOfOutput n n t 2) := by
  obtain ⟨P,z,hr,hs,hz⟩ := h
  apply (actual_mixed_iff_rank_two _).mpr
  refine ⟨![fun _ => 1,z],P,hr,fun i x y => ?_⟩
  fin_cases i
  · simpa [planePair,Matrix.sum_apply] using congrArg (fun A : Sq n => A x y) hs.symm
  · simpa [planePair,Matrix.sum_apply] using congrArg (fun A : Sq n => A x y) hz.symm

private theorem diagonal_blocks (U : Matrix (Fin n) (PlaneIndex m) ℂ)
    (V : Matrix (PlaneIndex m) (Fin n) ℂ) (C : Sq 2) (D : Sq m) :
    U * fromBlocks C 0 0 D * V =
      U.submatrix id Sum.inl * C * V.submatrix Sum.inl id +
      U.submatrix id Sum.inr * D * V.submatrix Sum.inr id := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

private theorem extend_diagonal (U : Matrix (Fin n) (PlaneIndex m) ℂ)
    (V : Matrix (PlaneIndex m) (Fin n) ℂ) (hu : U*V = 1)
    (a : ℂ) (D : Sq m) (hd : D ∈ planeImage m t) :
    U * fromBlocks (a • (1 : Sq 2)) 0 0 D * V ∈ planeImage n (t+1) := by
  obtain ⟨P,z,hr,hs,hz⟩ := hd
  let L := U.submatrix id (@Sum.inl (Fin 2) (Fin m))
  let R := V.submatrix (@Sum.inl (Fin 2) (Fin m)) id
  let X := U.submatrix id (@Sum.inr (Fin 2) (Fin m))
  let Y := V.submatrix (@Sum.inr (Fin 2) (Fin m)) id
  refine ⟨Fin.cons (L*R) (fun i => X*P i*Y),Fin.cons a z,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (rank_mul_le_left L R).trans (rank_le_width _)
    · exact (rank_mul_le_left (X*P j) Y).trans ((rank_mul_le_right X (P j)).trans (hr j))
  · have he := diagonal_blocks U V 1 1
    rw [fromBlocks_one,Matrix.mul_one,hu,Matrix.mul_one,Matrix.mul_one] at he
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_one]
    exact he.symm
  · rw [diagonal_blocks,Fin.sum_univ_succ,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [← hz,Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
    rfl

private theorem extend_off_diagonal (U : Matrix (Fin n) (PlaneIndex m) ℂ)
    (V : Matrix (PlaneIndex m) (Fin n) ℂ) (hu : U*V = 1)
    (a : ℂ) (D : Sq m) (hd : D ∈ planeImage m t)
    (F : Matrix (Fin 2) (Fin m) ℂ) (ha : ¬ D.charpoly.IsRoot a) :
    U * fromBlocks (a • (1 : Sq 2)) F 0 D * V ∈ planeImage n (t+1) := by
  let A := a • (1 : Sq m) - D
  have hi : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    unfold IsRoot at ha
    rw [eval_charpoly] at ha
    simp only [A, smul_one_eq_diagonal, scalar] at *
    exact ha
  let G := F * A⁻¹
  let R := fromBlocks (1 : Sq 2) G 0 (1 : Sq m)
  let L := fromBlocks (1 : Sq 2) (-G) 0 (1 : Sq m)
  have hl : L * R = 1 := by
    simp [L,R,fromBlocks_multiply,fromBlocks_one]
  have he : L * fromBlocks (a • (1 : Sq 2)) 0 0 D * R =
      fromBlocks (a • (1 : Sq 2)) F 0 D := by
    have hg : a • G - G * D = F := by
      have hh : G * A = F := by
        unfold G
        rw [Matrix.mul_assoc,nonsing_inv_mul _ hi,Matrix.mul_one]
      simpa only [A,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] using hh
    simp [L,R,fromBlocks_multiply,Matrix.smul_mul,← sub_eq_add_neg,hg]
  have h := extend_diagonal (U*L) (R*V) (by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U,hl,Matrix.mul_one,hu]) a D hd
  rw [← he]
  simpa only [Matrix.mul_assoc] using h

private theorem dense_away (D : Sq m) : Dense {a | D.charpoly.IsRoot a}ᶜ := by
  have aux (s : Set ℂ) (hs : s.Finite) : Dense sᶜ := by
    induction s,hs using Set.Finite.induction_on with
    | empty => simp
    | @insert x s _ _ ih =>
      rw [Set.insert_eq,Set.compl_union]
      exact (dense_compl_singleton x).inter_of_isOpen_left ih isOpen_compl_singleton
  exact aux _ (finite_setOfPred_isRoot D.charpoly_monic.ne_zero)

/-- Separate one scalar plane by a shear, first varying its eigenvalue,
then passing to the closure in the smaller block. -/
theorem extend_border (U : Matrix (Fin n) (PlaneIndex m) ℂ)
    (V : Matrix (PlaneIndex m) (Fin n) ℂ) (hu : U*V = 1)
    (a : ℂ) (D : Sq m) (hd : D ∈ closure (planeImage m t))
    (F : Matrix (Fin 2) (Fin m) ℂ) :
    U * fromBlocks (a • (1 : Sq 2)) F 0 D * V ∈ closure (planeImage n (t+1)) := by
  let f (x : ℂ) (Y : Sq m) := U * fromBlocks (x • (1 : Sq 2)) F 0 Y * V
  have hc : Continuous (f a) := by
    exact (continuous_const.matrix_mul (continuous_const.matrix_fromBlocks
      continuous_const continuous_const continuous_id)).matrix_mul continuous_const
  apply closure_minimal _ (isClosed_closure.preimage hc) hd
  intro Y hy
  have hc' : Continuous (fun x => f x Y) :=
    (continuous_const.matrix_mul ((continuous_id.smul continuous_const).matrix_fromBlocks
      continuous_const continuous_const continuous_const)).matrix_mul continuous_const
  apply closure_mono _ (hc'.continuousWithinAt.mem_closure_image (dense_away Y a))
  rintro _ ⟨x,hx,rfl⟩
  exact extend_off_diagonal U V hu x Y hy F hx

theorem paired_polynomial_sufficient (t n : ℕ) (hn : n = t+t) (B : Sq n) (p : ℂ[X])
    (hm : p.Monic) (hd : p.natDegree = t) (hs : B.charpoly = p^2) (hz : aeval B p = 0) :
    B ∈ closure (planeImage n t) := by
  induction t generalizing n p with
  | zero =>
    subst n
    apply subset_closure
    exact ⟨0,0,fun i => i.elim0,by ext i; exact Fin.elim0 i,by ext i; exact Fin.elim0 i⟩
  | succ t ih =>
    obtain rfl : n = t+t+2 := by omega
    obtain ⟨a,q,D,F,U,V,hu,_,he,hqm,hqd,hqs,hqz⟩ := plane_quotient B p hm hd hs hz
    rw [he]
    exact extend_border U V hu a D (ih _ rfl D q hqm hqd hqs hqz) F

theorem border_of_annihilator (t : ℕ) (B : Sq (t+t)) (p : ℂ[X])
    (hm : p.Monic) (hd : p.natDegree = t) (hs : B.charpoly = p^2) (hz : aeval B p = 0) :
    planePair 1 B ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t 2)) := by
  have hc : Continuous (fun A : Sq (t+t) => planePair 1 A) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [planePair] <;> fun_prop
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image
    (paired_polynomial_sufficient t _ rfl B p hm hd hs hz))
  rintro _ ⟨A,hA,rfl⟩
  exact planeImage_exact hA

end
end Incidence.BilinearTensor
