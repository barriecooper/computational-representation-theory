module

public import CRT.Algebraic.Deformation.Lifting.JointIdempotents
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-! Correct near-idempotents in the ambient row-sum operator norm. Compact
minimization replaces iteration and keeps the algebra fixed during each correction. -/

@[expose] public section

namespace Incidence.BilinearTensor

open Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section

variable {n k t : ℕ}

/-- The cubic Newton polynomial written with the increment factored.
This ring identity needs no commutation between distinct matrices. -/
theorem cubic_step {R : Type} [Ring R] (x : R) :
    3*x^2 - 2*x^3 - x = (x*x-x)*(1-x-x) := by
  noncomm_ring

/-- One cubic step, factored to expose both the drift and defect multiplier. -/
theorem cubic_defect {R : Type} [Ring R] (x : R) :
    let d := x*x-x
    let y := x + d*(1-x-x)
    y*y-y = d*(d*(d+d+d+d-1-1-1)) := by
  dsimp
  noncomm_ring

/-- Near a fixed projection, every closed subalgebra meeting a sufficiently
small neighbourhood contains a projection in the prescribed neighbourhood.
The drift from the input is bounded linearly in its defect.
The radius works simultaneously for all subalgebras. -/
theorem correct_near (e : Sq n) (he : e*e = e) {U : Set (Sq n)} (hu : U ∈ 𝓝 e) :
    ∀ᶠ x in 𝓝 e, ∀ A : Subalgebra ℂ (Sq n), x ∈ A →
      ∃ y ∈ A, y ∈ U ∧ y*y = y ∧
        dist y x ≤ 2 * (‖1-e-e‖ + 1) * ‖x*x-x‖ := by
  let d := fun x : Sq n => x*x-x
  let g := fun x : Sq n => d x * (d x+d x+d x+d x-1-1-1)
  let C := ‖(1 : Sq n)-e-e‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have hd : Continuous d := (continuous_id.matrix_mul continuous_id).sub continuous_id
  have hg : Continuous g :=
    hd.matrix_mul ((((((hd.add hd).add hd).add hd).sub continuous_const).sub
      continuous_const).sub continuous_const)
  have hgood : {x | x ∈ U ∧ ‖g x‖ < 1/2 ∧ ‖1-x-x‖ < C} ∈ 𝓝 e := by
    have h₁ := hg.norm.continuousAt (x := e) |>.eventually
      (gt_mem_nhds (show ‖g e‖ < 1/2 by simp [g,d,he]))
    have h₂ : Continuous (fun x : Sq n => ‖1-x-x‖) :=
      ((continuous_const.sub continuous_id).sub continuous_id).norm
    exact Filter.inter_mem hu (Filter.inter_mem h₁
      (h₂.continuousAt.eventually (gt_mem_nhds (show ‖1-e-e‖ < C by unfold C; linarith))))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hgood
  let bound := fun x => dist x e + 2*C*‖d x‖
  have hbound : Continuous bound := (continuous_id.dist continuous_const).add
    (continuous_const.mul hd.norm)
  filter_upwards [hbound.continuousAt.eventually
    (gt_mem_nhds (show bound e < r by simpa [bound,d,he] using hr))] with x hx
  let f := fun z => dist z x + 2*C*‖d z‖
  have hf : Continuous f := (continuous_id.dist continuous_const).add
    (continuous_const.mul hd.norm)
  have hsmall : f x + dist x e < r := by
    change bound x < r at hx
    simpa [f,bound,add_comm] using hx
  intro A ha
  let S := {z | z ∈ A ∧ f z ≤ f x}
  have hb : ∀ z, dist z x ≤ f z := fun z => le_add_of_nonneg_right (by positivity)
  have hs : IsCompact S := by
    apply (isCompact_closedBall x (f x)).of_isClosed_subset
    · exact A.toSubmodule.isClosed_of_finiteDimensional.inter (isClosed_le hf continuous_const)
    · exact fun z hz => Metric.mem_closedBall.mpr ((hb z).trans hz.2)
  obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn ⟨x,ha,le_rfl⟩ hd.norm.continuousOn
  obtain ⟨hu',hg',hc'⟩ := hball (Metric.mem_ball.mpr ((dist_triangle z x e).trans_lt
    ((add_le_add_left ((hb z).trans hz.2) (dist x e)).trans_lt hsmall)))
  refine ⟨z,hz.1,hu',?_,by simpa [f,d,C] using (hb z).trans hz.2⟩
  by_contra hn
  have hp : 0 < ‖d z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let y := z + d z*(1-z-z)
  have hy : ‖d y‖ < ‖d z‖ * (1/2) := by
    have h : d y = d z * g z := cubic_defect z
    rw [h]
    exact (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_left hg' hp)
  have hyS : y ∈ S := by
    refine ⟨A.add_mem hz.1 (A.mul_mem (A.sub_mem (A.mul_mem hz.1 hz.1) hz.1)
      (A.sub_mem (A.sub_mem A.one_mem hz.1) hz.1)), le_trans ?_ hz.2⟩
    have hdist : dist y z ≤ ‖d z‖ * C := by
      rw [dist_eq_norm,show y-z = d z*(1-z-z) by exact add_sub_cancel_left _ _]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hc'.le hp.le)
    unfold f
    nlinarith [dist_triangle y z x, mul_lt_mul_of_pos_left hy hc]
  have hm : ‖d z‖ ≤ ‖d y‖ := hmin hyS
  linarith

/-- The lifted projector can be kept at the target rank. -/
theorem nearby_projection_rank (e : Sq n) (he : e*e=e) :
    ∀ᶠ z in 𝓝 e, z*z=z → z.rank = e.rank := by
  let S := ((Finset.range (n+1)).image (fun i : ℕ => (i : ℂ))).erase e.trace
  have hc : Continuous (fun z : Sq n => z.trace) := continuous_id.matrix_trace
  filter_upwards [hc.continuousAt.eventually
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (show e.trace ∉ S by simp [S]))] with z hz hp
  have hn : z.trace ∉ S := hz
  have hm : z.trace = e.trace := by
    by_contra h
    apply hn
    apply Finset.mem_erase.mpr
    refine ⟨h,Finset.mem_image.mpr ⟨z.rank,Finset.mem_range.mpr ?_,(projection_rank z hp).symm⟩⟩
    exact Nat.lt_succ_of_le (by simpa using z.rank_le_card_width)
  rw [projection_rank z hp,projection_rank e he] at hm
  exact_mod_cast hm

/-- Simultaneous approximation of the embedded action and one distinguished
idempotent. No bound on a paired basis or its inverse is required. -/
theorem lift_projection {X : Fin k → Sq n}
    (ht : X ∈ closure {Y | Nonempty (PairedChart Y t)})
    (e : Sq n) (hm : e ∈ joint X) (he : e*e=e) :
    (X,e) ∈ closure {p : (Fin k → Sq n) × Sq n |
      Nonempty (PairedChart p.1 t) ∧ p.2 ∈ joint p.1 ∧
      p.2*p.2=p.2 ∧ p.2.rank=e.rank} := by
  obtain ⟨f,hf,ha,hmem⟩ := joint_section X _ hm
  apply mem_closure_iff_nhds.mpr
  intro W hw
  rw [nhds_prod_eq] at hw
  obtain ⟨U,hu,V,hv,hsub⟩ := Filter.mem_prod_iff.mp hw
  have hnear := correct_near e he (Filter.inter_mem hv (nearby_projection_rank e he))
  have hc : Tendsto f (𝓝 X) (𝓝 e) := ha ▸ hf.continuousAt (x := X)
  obtain ⟨Y,⟨hy,hcorr⟩,py⟩ := mem_closure_iff_nhds.mp ht _
    (Filter.inter_mem hu (hc.eventually hnear))
  obtain ⟨z,hz,⟨hzv,hr⟩,hp,_⟩ := hcorr (joint Y) (hmem Y)
  exact ⟨(Y,z),hsub ⟨hy,hzv⟩,py,hz,hp,hr hp⟩

end
end Incidence.BilinearTensor
