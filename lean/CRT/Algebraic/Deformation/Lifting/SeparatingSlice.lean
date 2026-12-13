module

public import CRT.Algebraic.Deformation.Lifting.PrimaryJets

@[expose] public section

namespace Incidence.BilinearTensor

open Polynomial Matrix Module Filter Topology
noncomputable section

variable {t n : ℕ}

private theorem preserve_eval (F : Module.End ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin n → ℂ))
    (hf : ∀ v ∈ W, F v ∈ W) (p : ℂ[X]) (v) (hv : v ∈ W) : aeval F p v ∈ W := by
  induction p using Polynomial.induction_on with
  | C a => simpa [Module.algebraMap_end_apply] using W.smul_mem a hv
  | add p q hp hq => rw [map_add,LinearMap.add_apply]; exact W.add_mem hp hq
  | monomial k a ih =>
    rw [pow_succ',← mul_assoc, mul_comm (C a) X,mul_assoc,map_mul,aeval_X,mul_apply_eq_comp]
    exact hf _ ih

/-- Cancel every root whose shifted operator is injective on W. -/
private theorem cancel_other_roots (F : Module.End ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin n → ℂ))
    (hf : ∀ v ∈ W, F v ∈ W) (u : Fin t → ℂ) (hu : Function.Injective u)
    (s : Finset (Fin t)) (hi : ∀ j ∈ s, ∀ v ∈ W, F v = u j • v → v = 0)
    (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree = s.card)
    (hr : ∀ j ∈ s, p.IsRoot (u j)) (v) (hv : v ∈ W) (he : aeval F p v = 0) : v = 0 := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [Finset.card_empty] at hd
    have h := eq_C_of_natDegree_eq_zero hd
    have hc : p.coeff 0 ≠ 0 := fun hz => hp (by rw [h,hz,map_zero])
    rw [h,aeval_C,Module.algebraMap_end_apply] at he
    exact (smul_eq_zero.mp he).resolve_left hc
  | @insert j s hj ih =>
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (hr j (Finset.mem_insert_self _ _))
    have hn : q ≠ 0 := fun hz => hp (by rw [hq,hz,mul_zero])
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,Finset.card_insert_of_notMem hj] at hd
    refine ih (fun i h => hi i (Finset.mem_insert_of_mem h)) q hn (by omega) ?_ ?_
    · intro i h
      have hh := hr i (Finset.mem_insert_of_mem h)
      rw [hq,IsRoot,eval_mul,eval_sub,eval_X,eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hu.ne (by rintro rfl; contradiction)))
    · rw [hq,map_mul,mul_apply_eq_comp,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
        Module.algebraMap_end_apply,sub_eq_zero] at he
      exact hi j (Finset.mem_insert_self _ _) _ (preserve_eval F W hf q v hv) he

private theorem isolate_root (F : Module.End ℂ (Fin n → ℂ)) (W : Submodule ℂ (Fin n → ℂ))
    (hf : ∀ v ∈ W, F v ∈ W) (u : Fin t → ℂ) (hu : Function.Injective u) (i : Fin t)
    (hi : ∀ j, i ≠ j → ∀ v ∈ W, F v = u j • v → v = 0)
    (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree = t)
    (hr : ∀ j, p.IsRoot (u j)) (he : aeval F p = 0) (v) (hv : v ∈ W) :
    F v = u i • v := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (hr i)
  have hn : q ≠ 0 := fun hz => hp (by rw [hq,hz,mul_zero])
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hd
  rw [← sub_eq_zero]
  apply cancel_other_roots F W hf u hu (Finset.univ.erase i)
    (fun j hj => hi j (Finset.mem_erase.mp hj).1.symm) q hn _ _
      _ (W.sub_mem (hf v hv) (W.smul_mem _ hv))
  · have h := DFunLike.congr_fun he v
    rw [hq,mul_comm,map_mul,mul_apply_eq_comp,map_sub,aeval_X,aeval_C,LinearMap.sub_apply,
      Module.algebraMap_end_apply] at h
    exact h
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  · intro j hj
    have hh := hr j
    rw [hq,IsRoot,eval_mul,eval_sub,eval_X,eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hu.ne (Finset.mem_erase.mp hj).1))

private theorem common_line (A B : Sq n) (h : A * B = B * A) (a : ℂ)
    (ha : Module.End.HasEigenvalue A.toLin' a) :
    ∃ (b : ℂ) (v : Fin n → ℂ), v ≠ 0 ∧ A *ᵥ v = a • v ∧ B *ᵥ v = b • v := by
  let W := Module.End.eigenspace A.toLin' a
  have hw : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ha
  have hb (v) (hv : v ∈ W) : B.toLin' v ∈ W := by
    have he : A *ᵥ v = a • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    simp only [toLin'_apply,mulVec_mulVec,h,← mulVec_smul]
    rw [← mulVec_mulVec,he]
  let G : Module.End ℂ W := B.toLin'.restrict hb
  obtain ⟨b,hb'⟩ := Module.End.exists_eigenvalue G
  obtain ⟨v,hv⟩ := hb'.exists_hasEigenvector
  exact ⟨b,v.val,fun hz => hv.2 (Subtype.ext hz),Module.End.mem_eigenspace_iff.mp v.property,
    congrArg Subtype.val hv.apply_eq_smul⟩

private theorem separate (B : Sq n) (a b : Fin t → ℂ) (ha : Function.Injective a) :
    ∃ x : ℂ, x ≠ 0 ∧ Function.Injective (fun i => a i + x*b i) ∧
      ∀ i j, i ≠ j → ((a i - (a j + x*b j)) • (1 : Sq n) + x • B).det ≠ 0 := by
  let u := fun (x : ℂ) i => a i + x*b i
  have h : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i j, i ≠ j →
      u x i ≠ u x j ∧ ((a i - u x j) • (1 : Sq n) + x • B).det ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h1 : Continuous (fun x => u x i - u x j) := by unfold u; fun_prop
    have h2 : Continuous (fun x => ((a i - u x j) • (1 : Sq n) + x • B).det) := by
      apply Continuous.matrix_det
      unfold u
      fun_prop
    have hn := sub_ne_zero.mpr (ha.ne hij)
    filter_upwards [h1.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa [u] using hn),
      h2.continuousAt.eventually_ne (x := 0) (y := 0) (by
        simpa [u,det_smul] using pow_ne_zero n hn)] with x hx hy
    exact fun _ => ⟨sub_ne_zero.mp hx,hy⟩
  have hn : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,hx,h'⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x,hx,fun i j he => Classical.byContradiction fun hn => (h' i j hn).1 he,fun i j h => (h' i j h).2⟩

/-- One separating combination suffices. On each eigenspace of the anchor
the perturbing operator is forced to be scalar, with no semisimplicity hypothesis. -/
theorem scalar_on_separated (A B : Sq n) (h : A * B = B * A)
    (a : Fin t → ℂ) (ha : Function.Injective a)
    (hev : ∀ i, Module.End.HasEigenvalue A.toLin' (a i))
    (hp : ∀ x : ℂ, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree = t ∧ aeval (A + x • B) p = 0) :
    ∃ b : Fin t → ℂ, ∀ i v, A *ᵥ v = a i • v → B *ᵥ v = b i • v := by
  choose b w hw hwA hwB using fun i => common_line A B h _ (hev i)
  obtain ⟨x,hx,hu,hd⟩ := separate B a b ha
  let u := fun i => a i + x*b i
  let F : Module.End ℂ (Fin n → ℂ) := (A + x • B).toLin'
  obtain ⟨p,hp',hdeg,he⟩ := hp x
  have hzero : aeval F p = 0 := by
    change aeval (toLinAlgEquiv' (A + x • B)) p = 0
    rw [aeval_algHom_apply,he,map_zero]
  have hr (j) : p.IsRoot (u j) := by
    have hw' : F (w j) = u j • w j := by
      simp only [F,u,toLin'_apply,add_mulVec,smul_mulVec,hwA,hwB,add_smul,mul_smul]
    have hh := Module.End.aeval_apply_of_mem_apply_eq_smul (p := p) hw'
    rw [hzero,LinearMap.zero_apply] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_right (hw j)
  refine ⟨b,fun i v hv => ?_⟩
  let W := Module.End.eigenspace A.toLin' (a i)
  have hf (y) (hy : y ∈ W) : F y ∈ W := by
    have hy' : A *ᵥ y = a i • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    have hc : A * (A + x • B) = (A + x • B) * A := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,h]
    unfold F; rw [toLin'_apply,toLin'_apply,mulVec_mulVec,hc,← mulVec_mulVec,hy',mulVec_smul]
  have hi (j) (hj : i ≠ j) (y) (hy : y ∈ W) (hy' : F y = u j • y) : y = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero (hd i j hj)
    have hA : A *ᵥ y = a i • y := Module.End.mem_eigenspace_iff.mp hy
    unfold F at hy'; rw [toLin'_apply,add_mulVec,smul_mulVec,hA] at hy'
    rw [add_mulVec,smul_mulVec,one_mulVec,sub_smul,smul_mulVec,mulVec_zero,
      sub_add_eq_add_sub,hy',sub_self]
  have hh := isolate_root F W hf u hu i hi p hp' hdeg hr hzero v
    (Module.End.mem_eigenspace_iff.mpr hv)
  unfold F u at hh; rw [toLin'_apply,add_mulVec,smul_mulVec,hv,add_smul,mul_smul] at hh
  exact smul_right_injective _ hx (add_left_cancel hh)

end
end Incidence.BilinearTensor
