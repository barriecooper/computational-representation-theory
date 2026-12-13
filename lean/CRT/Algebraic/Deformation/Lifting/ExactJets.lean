module

public import CRT.Algebraic.Deformation.Lifting.PrimaryJets

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module
noncomputable section

variable {t : ℕ} (B : Sq (t+t))

private theorem paired_of_basis (w : Basis (Double t) ℂ (Fin (t+t) → ℂ))
    (z : Fin t → ℂ) (hw : ∀ j, w j ∈ primaryJet B (repeated z j) 1) :
    ∃ (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
      (z : Fin t → ℂ), U * V = 1 ∧ V * U = 1 ∧ B = U * diagonal (repeated z) * V := by
  let E := w.equivFun.symm
  let U := LinearMap.toMatrix' E.toLinearMap
  let V := LinearMap.toMatrix' E.symm.toLinearMap
  have hu : U * V = 1 := by
    apply toLin'.injective
    rw [toLin'_mul,toLin'_one]
    simp [U,V]
  refine ⟨U,V,z,hu,?_,?_⟩
  · apply toLin'.injective
    rw [toLin'_mul,toLin'_one]
    simp [U,V]
  · have hx : B * U = U * diagonal (repeated z) := by
      ext i j
      have hj := hw j
      rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,pow_one,
        LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at hj
      have hcol : U.col j = w j := by
        rw [← mulVec_single_one]
        unfold U E
        rw [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,Basis.equivFun_symm_apply]
        simp [Pi.single_apply,ite_smul]
      rw [mul_diagonal,mul_comm]
      change (B *ᵥ U.col j) i = repeated z j * U.col j i
      rw [hcol]
      exact congrFun hj i
    rw [← hx,Matrix.mul_assoc,hu,Matrix.mul_one]

/-- Collect primary bases in two equally indexed halves, even when
many pairs have the same eigenvalue. -/
theorem paired_of_simple_jets
    (h : ∀ z, Even (B.charpoly.rootMultiplicity z) ∧
      finrank ℂ (pencilCycles B z 1) = B.charpoly.rootMultiplicity z) :
    ∃ (U : Matrix (Fin (t+t)) (Double t) ℂ) (V : Matrix (Double t) (Fin (t+t)) ℂ)
      (z : Fin t → ℂ), U * V = 1 ∧ V * U = 1 ∧ B = U * diagonal (repeated z) * V := by
  classical
  let S := fun z => primaryJet B z 1
  have hs (z) : finrank ℂ (S z) = B.charpoly.rootMultiplicity z :=
    (pencilCycleEquiv B z 1).finrank_eq.symm.trans (h z).2
  have he (z) : S z = Module.End.maxGenEigenspace B.toLin' z := by
    apply Submodule.eq_of_le_of_finrank_le (Module.End.genEigenspace_le_maximal _ _ _)
    rw [LinearMap.finrank_maxGenEigenspace_eq,charpoly_toLin',hs]
  have hd : DirectSum.IsInternal S := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨primary_independent B (fun _ => 1),by
      rw [show S = _ from funext he,Module.End.iSup_maxGenEigenspace_eq_top]⟩
  choose d hd' using fun z => (h z).1
  let I := fun z => Fin (d z)
  let J := Σ z, I z
  let b := fun z => (finBasisOfFinrankEq ℂ (S z) ((hs z).trans (hd' z))).reindex
    (finSumFinEquiv.symm : Fin (d z+d z) ≃ I z ⊕ I z)
  let e := Equiv.sigmaSumDistrib I I
  let a : Basis (J ⊕ J) ℂ (Fin (t+t) → ℂ) := (hd.collectedBasis b).reindex e
  have : Finite (J ⊕ J) := Module.Finite.finite_basis a
  have : Finite J := Finite.of_injective (Sum.inl : J → J ⊕ J) Sum.inl_injective
  let := Fintype.ofFinite J
  have hc := finrank_eq_card_basis a
  rw [finrank_pi,Fintype.card_fin,Fintype.card_sum] at hc
  let f := Fintype.equivFinOfCardEq (show Fintype.card J = t by omega)
  let g := Equiv.sumCongr f f
  let w := a.reindex g
  let z := fun i => (f.symm i).1
  have hw (j : Double t) : w j ∈ S (repeated z j) := by
    unfold w a
    rw [Basis.reindex_apply,Basis.reindex_apply]
    have hh : (e.symm (g.symm j)).1 = repeated z j := by cases j <;> rfl
    rw [← hh]
    exact hd.collectedBasis_mem b (e.symm (g.symm j))
  exact paired_of_basis B w z hw

private theorem simple_of_paired (U : Matrix (Fin (t+t)) (Double t) ℂ)
    (V : Matrix (Double t) (Fin (t+t)) ℂ) (z : Fin t → ℂ)
    (hu : U * V = 1) (hv : V * U = 1) (hb : B = U * diagonal (repeated z) * V) (x : ℂ) :
    finrank ℂ (pencilCycles B x 1) = B.charpoly.rootMultiplicity x := by
  let F : Module.End ℂ (Fin (t+t) → ℂ) := B.toLin' - x • 1
  have hstep (v) (j) : (V *ᵥ F v) j = (repeated z j - x) * (V *ᵥ v) j := by
    simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,toLin'_apply,
      mulVec_sub,mulVec_smul,mulVec_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [hb,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,← mulVec_mulVec,
      mulVec_diagonal,sub_mul]
  have hp (v) (j) (k : ℕ) : (V *ᵥ (F^k) v) j = (repeated z j - x)^k * (V *ᵥ v) j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,hstep,ih,pow_succ',mul_assoc]
  rw [(pencilCycleEquiv B x 1).finrank_eq,← charpoly_toLin',← LinearMap.finrank_maxGenEigenspace_eq]
  apply congrArg (fun S : Submodule ℂ (Fin (t+t) → ℂ) => finrank ℂ S)
  apply le_antisymm (Module.End.genEigenspace_le_maximal _ _ _)
  intro v hv'
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv'
  change (F^k) v = 0 at hk
  rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,pow_one]
  have he : V *ᵥ F v = 0 := by
    funext j
    have hh := hp v j k
    rw [hk,mulVec_zero,Pi.zero_apply] at hh
    rw [hstep,Pi.zero_apply]
    exact (mul_eq_zero.mp hh.symm).elim (fun h => mul_eq_zero_of_left (eq_zero_of_pow_eq_zero h) _)
      (fun h => mul_eq_zero_of_right _ h)
  change F v = 0
  simpa [mulVec_mulVec,hu] using congrArg (fun y => U *ᵥ y) he

theorem regular_exact_jets (T : Tensor (t+t) (t+t) 2) (L : Sq 2) (hl : IsUnit L)
    (hb : IsUnit (mixedContraction T (L 0)).det) :
    let A := (mixedContraction T (L 0))⁻¹ * mixedContraction T (L 1)
    T ∈ Set.range (@tensorOfOutput (t+t) (t+t) t 2) ↔
      ∀ z, Even (A.charpoly.rootMultiplicity z) ∧
        finrank ℂ (pencilCycles A z 1) = A.charpoly.rootMultiplicity z := by
  intro A
  constructor
  · intro ht z
    obtain ⟨U,V,w,hu,hv,h⟩ := (regular_exact_pencil T L hl hb).mp ht
    obtain ⟨p,hm,_,hs,_⟩ := (regular_border_pencil_iff T L hl hb).mp (subset_closure ht)
    refine ⟨?_,simple_of_paired A U V w hu hv h z⟩
    change A.charpoly = p^2 at hs
    rw [hs,pow_two,rootMultiplicity_mul (mul_ne_zero hm.ne_zero hm.ne_zero)]
    exact ⟨_,rfl⟩
  · exact fun h => (regular_exact_pencil T L hl hb).mpr (paired_of_simple_jets A h)

end
end Incidence.BilinearTensor
