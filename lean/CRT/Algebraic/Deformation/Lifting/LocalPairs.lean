module

public import CRT.Algebraic.Deformation.Lifting.LocalCorrection

/-! Select the paired coordinates of an algebra projector. Only the projector
and tuple need converge, while all changes of coordinates on the limit are fixed. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n m k t s : ℕ}

/-- Actual mixed output tensors, with one common list of products across slices. -/
def programs (n k t : ℕ) := Set.range (@tensorOfOutput n n t k)

/-- A finite labelled list of pairs compiles, including an empty list. -/
theorem compile_pairs {ι : Type} [Fintype ι] (T : Tensor m m k)
    (a b : Fin m → ι → ℂ) (c d : ι → Fin m → ℂ) (w : Fin k → ι → ℂ)
    (h : ∀ i x y, T i x y = ∑ j, (a x j * w i j * c j y + b x j * w i j * d j y)) :
    T ∈ programs m k (Fintype.card ι) := by
  let f := (Fintype.equivFin ι).symm
  apply (paired_slices _).mpr
  refine ⟨Matrix.of (fun x => Sum.elim (a x ∘ f) (b x ∘ f)),Matrix.of (Sum.elim (c ∘ f) (d ∘ f)),
    fun i => w i ∘ f,fun i => ?_⟩
  ext x y
  change T i x y = _
  rw [h,Matrix.mul_apply]
  simp only [mul_diagonal,Fintype.sum_sum_type,repeated,Sum.elim_inl,Sum.elim_inr,
    Matrix.of_apply,Function.comp_apply,← Finset.sum_add_distrib]
  exact (Fintype.sum_equiv f _ _ (fun _ => rfl)).symm

theorem PairedChart.faithful {X : Fin k → Sq n} (p : PairedChart X t) :
    Function.Injective (model p.U p.V) := by
  intro x y he
  funext i
  have h := congrArg (fun M : Sq n => p.V * M * p.U) he
  simp only [model,LinearMap.coe_mk,AddHom.coe_mk,← Matrix.mul_assoc,p.vu,
    Matrix.one_mul] at h
  rw [Matrix.mul_assoc, p.vu,Matrix.mul_one,Matrix.mul_assoc,p.vu,Matrix.mul_one] at h
  simpa [repeated] using congrArg (fun M : Matrix (Double t) (Double t) ℂ =>
    M (.inl i) (.inl i)) h

theorem PairedChart.projector {X : Fin k → Sq n} (p : PairedChart X t)
    (e : Sq n) (hm : e ∈ joint X) (he : e*e=e) :
    ∃ s, e.rank = s+s ∧ ∀ {m : ℕ} (K : Matrix (Fin m) (Fin n) ℂ)
      (J : Matrix (Fin n) (Fin m) ℂ),
      (fun i => K * (e * X i) * J) ∈ programs m k s := by
  classical
  obtain ⟨z,rfl⟩ := p.covers e hm
  rw [← p.product] at he
  have hz (i : Fin t) : z i * z i = z i := by
    exact congrFun (p.faithful he) i
  let S := {i : Fin t // z i ≠ 0}
  have ho (i : S) : z i = 1 := mul_left_cancel₀ i.property ((hz i).trans (mul_one _).symm)
  have split (f : Fin t → ℂ) (hf : ∀ i, z i = 0 → f i = 0) :
      ∑ i, f i = ∑ i : S, f i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => z i ≠ 0) f]
    have hzero : ∑ i : {i // ¬ z i ≠ 0}, f i = 0 :=
      Finset.sum_eq_zero fun i _ => hf i (not_not.mp i.property)
    rw [hzero,add_zero]
  refine ⟨Fintype.card S,?_,?_⟩
  · have h := projection_rank _ ((p.product z z).symm.trans he)
    have hs : ∑ i, z i = (Fintype.card S : ℂ) := by
      rw [split z (fun _ h => h)]
      simp [ho]
    change (p.U * diagonal (repeated z) * p.V).trace = _ at h
    rw [trace_mul_comm _ p.V,← Matrix.mul_assoc,p.vu,Matrix.one_mul,trace_diagonal,
      Fintype.sum_sum_type] at h
    simp only [repeated,Sum.elim_inl,Sum.elim_inr,hs] at h
    exact_mod_cast h.symm
  · intro m K J
    let L := K * p.U
    let R := p.V * J
    apply compile_pairs _ (fun x (i : S) => L x (.inl i)) (fun x i => L x (.inr i.val))
      (fun i => R (.inl i.val)) (fun i => R (.inr i.val)) (fun j i => p.weights j i.val)
    intro i x y
    rw [p.eqn,← p.product]
    have h : K * model p.U p.V (z * p.weights i) * J =
        L * diagonal (repeated (z * p.weights i)) * R := by
      simp only [model,LinearMap.coe_mk,AddHom.coe_mk,L,R,Matrix.mul_assoc]
    rw [h,Matrix.mul_apply]
    simp only [mul_diagonal,Fintype.sum_sum_type,repeated,Sum.elim_inl,Sum.elim_inr,
      Pi.mul_apply,← Finset.sum_add_distrib]
    rw [split _ (by intro j hj; simp [hj])]
    simp only [ho,one_mul]

/-- Every algebra projection selects whole pairs, even below saturation.
Fixed rectangular maps can be applied before passing to the limit. -/
theorem local_pairs {X : Fin k → Sq n} (ht : X ∈ closure {Y | Nonempty (PairedChart Y t)})
    (e : Sq n) (hm : e ∈ joint X) (he : e*e=e) :
    ∃ s, e.rank = s+s ∧ ∀ {m : ℕ} (K : Matrix (Fin m) (Fin n) ℂ)
      (J : Matrix (Fin n) (Fin m) ℂ),
      (fun i => K * (e * X i) * J) ∈ closure (programs m k s) := by
  have h := lift_projection ht e hm he
  obtain ⟨⟨Y,z⟩,_,⟨p⟩,hz,hp,hr⟩ := mem_closure_iff_nhds.mp h _ Filter.univ_mem
  obtain ⟨s,hs,_⟩ := p.projector z hz hp
  change z.rank = e.rank at hr
  refine ⟨s,hr.symm.trans hs,?_⟩
  intro m K J
  let F := fun q : (Fin k → Sq n) × Sq n => fun i => K * (q.2 * q.1 i) * J
  have hc : Continuous F := continuous_pi fun i =>
    (continuous_const.matrix_mul (continuous_snd.matrix_mul
      ((continuous_apply i).comp continuous_fst))).matrix_mul continuous_const
  apply closure_mono _ (hc.continuousWithinAt.mem_closure_image h)
  rintro _ ⟨⟨W,a⟩,⟨⟨b⟩,ha,hb,hc'⟩,rfl⟩
  obtain ⟨r,hr',hw⟩ := b.projector a ha hb
  change a.rank = e.rank at hc'
  have eq : r = s := by omega
  subst r
  exact hw K J

end
end Incidence.BilinearTensor
