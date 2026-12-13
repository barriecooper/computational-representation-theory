module

public import CRT.Algebraic.Deformation.Lifting.PairedAction

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module ProductWitnessTangent ProjectiveProductPrograms Filter Topology
noncomputable section

variable {n k t d : ℕ}

theorem doubled_closed : IsClosed {p : Sq n × Sq d | Doubled p.1 p.2} := by
  have h : {p : Sq n × Sq d | Doubled p.1 p.2} =
      {p : Sq n × Sq d | p.1.trace = 2 * p.2.trace} ∩
      ⋂ z : ℂ, {p : Sq n × Sq d | (scalar _ z - p.1).det = (scalar _ z - p.2).det ^ 2} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Doubled]
    refine and_congr_right fun _ => ⟨fun he z => ?_,fun he => Polynomial.funext fun z => ?_⟩
    · rw [← eval_charpoly,he,Polynomial.eval_pow,eval_charpoly]
    · rw [Polynomial.eval_pow,eval_charpoly,eval_charpoly,he]
  rw [h]
  exact (isClosed_eq continuous_fst.matrix_trace
    (continuous_const.mul continuous_snd.matrix_trace)).inter
      (isClosed_iInter fun _ => isClosed_eq (continuous_const.sub continuous_fst).matrix_det
        ((continuous_const.sub continuous_snd).matrix_det.pow 2))

variable {X : Fin k → Sq n}

/-- A fixed decoder is equivalent to choosing pivot coordinates after a
linear change in the ambient space. -/
theorem frame_nearby (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → Sq n)
    (hv : ∀ j, v j ∈ joint X) (hr : columns R v = 1) :
    ∃ F : (Fin k → Sq n) → Fin d → Sq n, Continuous F ∧ F X = v ∧
      (∀ Y j, F Y j ∈ joint Y) ∧ ∀ᶠ Y in 𝓝 X, IsUnit (columns R (F Y)).det := by
  choose f hc he hm using fun j => joint_section X _ (hv j)
  let F (Y) (j) := f j Y
  have h : Continuous F := continuous_pi hc
  have h' : F X = v := funext he
  refine ⟨F,h,h',fun Y j => hm j Y,?_⟩
  simp only [isUnit_iff_ne_zero]
  exact ((continuous_columns R).comp h).matrix_det.continuousAt.eventually_ne
    (by simp [h',hr])

theorem frame_bound (ht : X ∈ closure {Y | Nonempty (PairedChart Y t)})
    (R : Sq n →ₗ[ℂ] (Fin d → ℂ)) (v : Fin d → Sq n)
    (hv : ∀ j, v j ∈ joint X) (hr : columns R v = 1) : d ≤ t := by
  obtain ⟨F,_,_,h,h'⟩ := frame_nearby R v hv hr
  obtain ⟨Y,⟨p⟩,hy⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually h').exists
  exact p.dimension R _ (h Y) hy

/-- Multiplication columns on the saturated locus, with no assumption
about convergence of the diagonalizing matrices. -/
theorem frame_doubled {Z : Fin k → Sq (t+t)}
    (ht : Z ∈ closure {Y | Nonempty (PairedChart Y t)})
    (R : Sq (t+t) →ₗ[ℂ] (Fin t → ℂ)) (v : Fin t → Sq (t+t))
    (hv : ∀ j, v j ∈ joint Z) (hr : columns R v = 1) (a : Sq (t+t)) (ha : a ∈ joint Z) :
    Doubled a (columns R (fun j => a * v j)) := by
  obtain ⟨F,hc,he,hm,hu⟩ := frame_nearby R v hv hr
  obtain ⟨g,hg,ha',hg'⟩ := joint_section Z a ha
  let M Y := columns R (F Y)
  let N Y := columns R (fun j => g Y * F Y j)
  have hM : Continuous M := (continuous_columns R).comp hc
  have hN : Continuous N := (continuous_columns R).comp
    (continuous_pi fun j => hg.matrix_mul ((continuous_apply j).comp hc))
  have h1 : M Z = 1 := by unfold M; rw [he,hr]
  have hi : ContinuousAt (fun Y => (M Y)⁻¹) Z := by
    apply ContinuousAt.comp (f := M) _ hM.continuousAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (by rw [h1,det_one]; exact one_ne_zero)
  let L Y := (g Y,(M Y)⁻¹ * N Y)
  have hl : ContinuousAt L Z := hg.continuousAt.prodMk_nhds (hi.mul hN.continuousAt)
  have hf : ∃ᶠ Y in 𝓝 Z, L Y ∈ {p | Doubled p.1 p.2} := by
    apply ((mem_closure_iff_frequently.mp ht).and_eventually hu).mono
    rintro Y ⟨⟨p⟩,hy⟩
    exact p.doubled R _ (hm Y) hy _ (hg' Y)
  have hh : Doubled (g Z) ((M Z)⁻¹ * N Z) := doubled_closed.mem_of_frequently_of_tendsto hf hl
  simpa only [N,h1,inv_one,Matrix.one_mul,ha',he] using hh

theorem basis_decoder (A : Subalgebra ℂ (Sq n)) (b : Basis (Fin d) ℂ A) :
    ∃ R : Sq n →ₗ[ℂ] (Fin d → ℂ), (∀ a : A, R a.val = b.equivFun a) ∧
      columns R (fun j => (b j).val) = 1 := by
  obtain ⟨R,hR⟩ := LinearMap.exists_extend (p := A.toSubmodule) b.equivFun.toLinearMap
  have h (a : A) : R a.val = b.equivFun a := LinearMap.congr_fun hR a
  refine ⟨R,h,?_⟩
  ext i j
  change R (b j).val i = _
  rw [h,b.equivFun_self,Matrix.one_apply]
  simp [eq_comm]

theorem border_joint_bound (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k))) :
    finrank ℂ (joint (chart b T)) ≤ t := by
  let A := joint (chart b T)
  let e := finBasis ℂ A
  obtain ⟨R,_,he⟩ := basis_decoder A e
  exact frame_bound (border_chart T b hb ht) R _ (fun j => (e j).property) he

theorem border_regular_action (T : Tensor (t+t) (t+t) k) (b : Fin k → ℂ)
    (hb : IsUnit (mixedContraction T b).det)
    (ht : T ∈ closure (Set.range (@tensorOfOutput (t+t) (t+t) t k)))
    (e : Basis (Fin t) ℂ (joint (chart b T))) (a : joint (chart b T)) :
    Doubled a.val (LinearMap.toMatrix e e (LinearMap.mul ℂ _ a)) := by
  obtain ⟨R,hR,he⟩ := basis_decoder _ e
  have h := frame_doubled (border_chart T b hb ht) R _ (fun j => (e j).property) he _ a.property
  have he' : columns R (fun j => a.val * (e j).val) =
      LinearMap.toMatrix e e (LinearMap.mul ℂ _ a) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact congrFun (hR (a * e j)) i
  rwa [he'] at h

end
end Incidence.BilinearTensor
