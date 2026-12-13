module

public import CRT.Algebraic.Deformation.Lifting.PlaneSelection

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module Submodule
noncomputable section

abbrev PlaneIndex (m : ℕ) := Fin 2 ⊕ Fin m

variable {m n : ℕ}

private def splitVectors (m : ℕ) :
    (PlaneIndex m → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin m → ℂ) where
  toEquiv := Equiv.sumArrowEquivProdArrow _ _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem adapted_plane (W : Submodule ℂ (Fin (m+2) → ℂ)) (hw : finrank ℂ W = 2) :
    ∃ (U : Matrix (Fin (m+2)) (PlaneIndex m) ℂ) (V : Matrix (PlaneIndex m) (Fin (m+2)) ℂ),
      U * V = 1 ∧ V * U = 1 ∧ (∀ j, U.col (.inl j) ∈ W) ∧
      ∀ x ∈ W, ∀ i, (V *ᵥ x) (.inr i) = 0 := by
  obtain ⟨Z,hz⟩ := W.exists_isCompl
  have hd := finrank_add_eq_of_isCompl hz
  rw [hw,finrank_pi,Fintype.card_fin] at hd
  let f : (Fin 2 → ℂ) ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (by simp [hw])
  let g : (Fin m → ℂ) ≃ₗ[ℂ] Z := LinearEquiv.ofFinrankEq _ _
    (by rw [finrank_pi,Fintype.card_fin]; omega)
  let E := ((splitVectors m).trans (f.prodCongr g)).trans (W.prodEquivOfIsCompl Z hz)
  have he (x) : E x = (f (x ∘ Sum.inl) : Fin (m+2) → ℂ) + (g (x ∘ Sum.inr) : Fin (m+2) → ℂ) := rfl
  let U := LinearMap.toMatrix' E.toLinearMap
  let V := LinearMap.toMatrix' E.symm.toLinearMap
  refine ⟨U,V,?_,?_,?_,?_⟩
  · apply toLin'.injective
    rw [toLin'_mul,toLin'_one]
    simp [U,V]
  · apply toLin'.injective
    rw [toLin'_mul,toLin'_one]
    simp [U,V]
  · intro j
    rw [← mulVec_single_one]
    unfold U
    rw [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,he]
    have hv : (Pi.single (Sum.inl j) (1:ℂ) : PlaneIndex m → ℂ) ∘ Sum.inr = 0 := by
      funext i; simp
    rw [hv,map_zero,Submodule.coe_zero,add_zero]
    exact Subtype.property _
  · intro x hx i
    let y : PlaneIndex m → ℂ := Sum.elim (f.symm ⟨x,hx⟩) 0
    have hy : E y = x := by
      rw [he]
      change (f (f.symm ⟨x,hx⟩) : Fin (m+2) → ℂ) + (g 0 : Fin (m+2) → ℂ) = x
      simp
    unfold V
    rw [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,← hy,LinearEquiv.symm_apply_apply]
    rfl

private theorem eval_intertwine (B : Sq n) (D : Sq m) (S : Matrix (Fin m) (Fin n) ℂ)
    (h : S * B = D * S) (q : ℂ[X]) : S * aeval B q = aeval D q * S := by
  induction q using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_smul]
  | add p q hp hq => rw [map_add,map_add,Matrix.mul_add,Matrix.add_mul,hp,hq]
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval B) _ X,map_mul (aeval D) _ X,
      aeval_X,aeval_X,← Matrix.mul_assoc,ih,Matrix.mul_assoc,h,Matrix.mul_assoc]

/-- Quotient by the selected plane. The remaining pencil again satisfies
both polynomial conditions, even when the selected root occurs again. -/
theorem plane_quotient {t : ℕ} (B : Sq (t+t+2)) (p : ℂ[X]) (hm : p.Monic)
    (hd : p.natDegree = t+1) (hs : B.charpoly = p^2) (hz : aeval B p = 0) :
    ∃ (a : ℂ) (q : ℂ[X]) (D : Sq (t+t)) (F : Matrix (Fin 2) (Fin (t+t)) ℂ)
      (U : Matrix (Fin (t+t+2)) (PlaneIndex (t+t)) ℂ)
      (V : Matrix (PlaneIndex (t+t)) (Fin (t+t+2)) ℂ),
      U * V = 1 ∧ V * U = 1 ∧ B = U * fromBlocks (a • (1 : Sq 2)) F 0 D * V ∧
      q.Monic ∧ q.natDegree = t ∧ D.charpoly = q^2 ∧ aeval D q = 0 := by
  obtain ⟨a,q,W,hp,hqm,hqd,hw,hq,hker⟩ := eigenplane B p hm hd hs hz
  obtain ⟨U,V,hu,hv,hl,hr⟩ := adapted_plane W hw
  let T := V * B * U
  let D := T.toBlocks₂₂
  let F := T.toBlocks₁₂
  have ht (j : Fin 2) : T.col (.inl j) = a • Pi.single (.inl j) 1 := by
    have he := LinearMap.mem_ker.mp (hker (hl j))
    rw [toLin'_apply,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
    unfold T
    rw [← mulVec_single_one,← mulVec_mulVec,mulVec_single_one,← mulVec_mulVec,
      ← he,mulVec_smul,← mulVec_single_one U,mulVec_mulVec,hv,one_mulVec]
  have he : T = fromBlocks (a • (1 : Sq 2)) F 0 D := by
    ext (i|i) (j|j)
    · simpa [col,Pi.single_apply,Matrix.one_apply] using congrFun (ht j) (Sum.inl i)
    · rfl
    · simpa [col,Pi.single_apply] using congrFun (ht j) (Sum.inr i)
    · rfl
  refine ⟨a,q,D,F,U,V,hu,hv,?_,hqm,hqd,?_,?_⟩
  · rw [← he]
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  · have hc : T.charpoly = B.charpoly := by
      unfold T
      rw [charpoly_mul_comm_of_le _ _ (by simp [PlaneIndex,add_comm]),
        ← Matrix.mul_assoc U V,hu,Matrix.one_mul]
      simp [PlaneIndex,add_comm]
    have ha : (a • (1 : Sq 2)).charpoly = (X-C a)^2 := by
      rw [smul_one_eq_diagonal,charpoly_diagonal]
      simp
    rw [he,charpoly_fromBlocks_zero₂₁,ha,hs,hp,mul_pow] at hc
    exact mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero a)) hc
  · let S := V.submatrix Sum.inr id
    let R := U.submatrix id Sum.inr
    have hsr : S * R = 1 := by
      ext i j
      change (V*U) (.inr i) (.inr j) = _
      rw [hv]
      simp [Matrix.one_apply]
    have hsb : S * B = D * S := by
      have htv : V * B = T * V := by
        unfold T
        rw [Matrix.mul_assoc _ U,hu,Matrix.mul_one]
      ext i j
      change (V*B) (.inr i) j = _
      rw [htv,he,Matrix.mul_apply,Fintype.sum_sum_type]
      simp [S,Matrix.mul_apply]
    have hzero : S * aeval B q = 0 := by
      ext i j
      change (V *ᵥ (aeval B q).col j) (.inr i) = 0
      apply hr
      rw [← mulVec_single_one]
      exact hq ⟨_,rfl⟩
    rw [eval_intertwine B D S hsb] at hzero
    exact (show aeval D q = 0 by
      rw [← Matrix.mul_one (aeval D q),← hsr,← Matrix.mul_assoc,hzero,Matrix.zero_mul])

end
end Incidence.BilinearTensor
