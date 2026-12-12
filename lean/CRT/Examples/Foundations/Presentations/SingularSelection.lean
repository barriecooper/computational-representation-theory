module

public import CRT.Algebraic.Deformation.Lifting.StagedSchur

@[expose] public section

namespace Incidence.Linearized.Schur.SelectionControl

open scoped RealInnerProductSpace

noncomputable section

abbrev States := WithLp 2 (ℝ × ℝ)

def sumStates : States →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def repeatState : ℝ →ₗ[ℝ] States :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.id.prod LinearMap.id)

def coupling : States →ₗ[ℝ] ℝ := -sumStates

def combinedInternal : States →ₗ[ℝ] States := repeatState.comp sumStates

def stateDifference : States →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap

def differenceLift : ℝ →ₗ[ℝ] States :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.id.prod (-LinearMap.id))

def firstBoundary : States →ₗ[ℝ] States := differenceLift.comp stateDifference

def firstCoupling : ℝ →ₗ[ℝ] States := -differenceLift

theorem joint_coupling_adjoint (p : ℝ) :
    LinearMap.adjoint coupling p = WithLp.toLp 2 (-p,-p) := by
  let a := LinearMap.adjoint coupling p
  let b : States := WithLp.toLp 2 (-p,-p)
  have he (z : States) : ⟪z,a⟫ = ⟪z,b⟫ := by
    change ⟪z,LinearMap.adjoint coupling p⟫ = ⟪z,b⟫
    rw [LinearMap.adjoint_inner_right coupling,WithLp.prod_inner_apply]
    change ⟪-(z.fst+z.snd),p⟫ = ⟪z.fst,-p⟫ + ⟪z.snd,-p⟫
    simp
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪a-b,a-b⟫ = 0
  rw [inner_sub_right,he,sub_self]

theorem first_coupling_adjoint (p v : ℝ) :
    LinearMap.adjoint firstCoupling (WithLp.toLp 2 (p,v)) = -p+v := by
  have he := LinearMap.adjoint_inner_right firstCoupling (1:ℝ) (WithLp.toLp 2 (p,v))
  rw [WithLp.prod_inner_apply] at he
  have h : firstCoupling (1 : ℝ) = WithLp.toLp 2 (-1,1) := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    change (-1,-(-1:ℝ)) = (-1,1)
    simp
  rw [h] at he
  change ⟪(1:ℝ),LinearMap.adjoint firstCoupling (WithLp.toLp 2 (p,v))⟫ =
    ⟪-(1:ℝ),p⟫+⟪(1:ℝ),v⟫ at he
  simpa [Real.inner_apply] using he

theorem joint_requires_sum (p : ℝ) (u : States) :
    combinedInternal u = -LinearMap.adjoint coupling p ↔ u.fst+u.snd = p := by
  rw [joint_coupling_adjoint]
  constructor
  · intro h
    have he := congrArg WithLp.fst h
    change u.fst+u.snd = -(-p) at he
    simpa using he
  · intro h
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    change (u.fst+u.snd,u.fst+u.snd) = (-(-p),-(-p))
    rw [h,neg_neg]

theorem joint_selected (p : ℝ) :
    singularExtension coupling combinedInternal p = WithLp.toLp 2 (p/2,p/2) := by
  let v : States := WithLp.toLp 2 (p/2,p/2)
  have hv : combinedInternal v = -LinearMap.adjoint coupling p := (joint_requires_sum p v).mpr (by
    change p/2+p/2=p
    ring)
  have he := extension_compatible coupling combinedInternal p ⟨v,hv⟩
  let u := singularExtension coupling combinedInternal p
  have hu : u.fst+u.snd = p := (joint_requires_sum p u).mp he
  have hk (z : States) (hz : z.fst+z.snd = p) : ‖v‖^2 ≤ ‖z‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖p/2‖^2+‖p/2‖^2 ≤ ‖z.fst‖^2+‖z.snd‖^2
    rw [Real.norm_eq_abs,sq_abs,Real.norm_eq_abs,sq_abs,Real.norm_eq_abs,sq_abs]
    nlinarith [sq_nonneg (z.fst-z.snd),congrArg (fun s : ℝ => s^2) hz]
  have hm := singular_extension_minimum_norm coupling combinedInternal p ⟨v,hv⟩ v hv
  have hz : ‖v-u‖ = 0 := by nlinarith only [hk u hu,hm,sq_nonneg ‖v-u‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem first_selected (p v : ℝ) :
    singularExtension firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (WithLp.toLp 2 (p,v)) = p-v := by
  have hc : -LinearMap.adjoint firstCoupling (WithLp.toLp 2 (p,v)) ∈
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).range := ⟨_,rfl⟩
  have he := extension_compatible firstCoupling LinearMap.id (WithLp.toLp 2 (p,v)) hc
  rw [first_coupling_adjoint] at he
  change singularExtension firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (WithLp.toLp 2 (p,v)) = -(-p+v) at he
  rw [he]
  ring

theorem first_effective_zero :
    singularEffective firstBoundary firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = 0 := by
  apply LinearMap.ext
  intro v
  have h := first_selected v.fst v.snd
  change singularExtension firstCoupling LinearMap.id v = v.fst-v.snd at h
  change firstBoundary v+firstCoupling (singularExtension firstCoupling LinearMap.id v) = 0
  rw [h]
  apply (WithLp.equiv 2 (ℝ × ℝ)).injective
  apply Prod.ext
  · change v.fst-v.snd + -(v.fst-v.snd) = 0
    exact add_neg_cancel _
  · change -(v.fst-v.snd) + -(-(v.fst-v.snd)) = 0
    exact add_neg_cancel _

/-- Retaining the eliminated squared norm recovers the actual joint
selection in the singular example. -/
theorem induced_objective_restores_joint (p v : ℝ)
    (h : ∀ u : ℝ, v^2 + (p-v)^2 ≤ u^2 + (p-u)^2) :
    WithLp.toLp 2 (v, singularExtension firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (WithLp.toLp 2 (p,v))) = singularExtension coupling combinedInternal p := by
  have hv : v = p/2 := by
    have hs := h (p/2)
    have hz : (v-p/2)^2 ≤ 0 := by nlinarith only [hs]
    by_contra hv
    exact (not_lt_of_ge hz) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))
  rw [hv, first_selected, joint_selected]
  congr 2
  ring

/-- Two elimination routes have different selected states for the same
zero boundary force. The staged route sets the surviving free variable
to zero, while the joint minimum uses both coordinates. -/
theorem selected_states_differ (p : ℝ) (hp : p ≠ 0) :
    let T := singularEffective firstBoundary firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    let S := splitSystem T
    let v := singularExtension S.observe S.state p
    let w := singularExtension firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (WithLp.toLp 2 (p,v))
    WithLp.toLp 2 (v,w) ≠ singularExtension coupling combinedInternal p := by
  rw [first_effective_zero]
  let S := splitSystem (0 : States →ₗ[ℝ] States)
  have ho : S.observe = 0 := by apply LinearMap.ext; intro v; rfl
  have hv : singularExtension S.observe S.state p = 0 := by
    rw [ho]
    unfold singularExtension
    simp
  change WithLp.toLp 2 (singularExtension S.observe S.state p,_) ≠ _
  rw [hv,first_selected,joint_selected]
  intro he
  have h := congrArg WithLp.fst he
  change (0:ℝ) = p/2 at h
  exact hp (by linarith)

theorem selected_boundary_force (p : ℝ) :
    (system (LinearMap.id : ℝ →ₗ[ℝ] ℝ) coupling combinedInternal).Attains p 0 ∧
    (splitSystem (P := ℝ) (V := States) (jointForce (P := ℝ) (V := ℝ) (W := ℝ) firstBoundary firstCoupling (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).Attains p 0 := by
  constructor
  · let v : States := WithLp.toLp 2 (p/2,p/2)
    have hv : combinedInternal v = -LinearMap.adjoint coupling p :=
      (joint_requires_sum p v).mpr (by change p/2+p/2=p; ring)
    refine ⟨⟨v,hv⟩,?_⟩
    change -(p/2+p/2)+p = 0
    ring
  · apply (split_attains _ p 0).mpr
    refine ⟨WithLp.toLp 2 (0,p),?_⟩
    apply (reassociate (P := ℝ) (V := ℝ) (W := ℝ)).injective
    apply (WithLp.equiv 2 (States × ℝ)).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 (ℝ × ℝ)).injective
      apply Prod.ext
      · change p - 0 + -p = 0
        ring
      · change -(p-0)+ -(-p) = 0
        ring
    · change LinearMap.adjoint firstCoupling (WithLp.toLp 2 (p,0)) + p = 0
      rw [first_coupling_adjoint]
      ring


end

end Incidence.Linearized.Schur.SelectionControl
