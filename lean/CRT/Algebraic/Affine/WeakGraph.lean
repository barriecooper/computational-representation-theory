module

public import CRT.Algebraic.Affine.ContractedHodge
public import CRT.Algebraic.Deformation.Lifting.WeakPrice

/-! # Weak rows factor isometrically through the strong component graph -/

@[expose] public section
noncomputable section
namespace Incidence.AffineGraph.Graph
open LinearMap SilentRows Budget
open scoped RealInnerProductSpace
variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
  (G : Graph V E) (H : Graph V F) (q : V → W)
  (m : V → ℝ) (hm : ∀ i, 0 < m i) (w : E → ℝ) (hw : ∀ i, 0 < w i)
  (v : F → ℝ) (hv : ∀ i, 0 < v i)
  (component : ∀ i j, q i = q j ↔ Relation.EqvGen G.joins i j)

omit [Fintype W] in
include component in
theorem component_kernel : ker (G.euclideanDelta m hm w hw) = blocks q m hm := by
  refine le_antisymm (G.parallel_kernel q m hm w hw fun i j => (component i j).mp) ?_
  intro x hx
  obtain ⟨a,rfl⟩ := (weightedCoordinates m hm).surjective x
  rw [mem_ker,coordinates]
  have z : G.deltaOver a = 0 := by
    funext e
    exact sub_eq_zero.mpr ((equal_labels q m hm a).mp hx _ _
      ((component _ _).mpr (.symm _ _ (.rel _ _ ⟨e,rfl,rfl⟩))))
  rw [z,map_zero]

variable [DecidableEq W] (hq : Function.Surjective q)

theorem embed_norm (x : Space W) : ‖embed q hq m hm x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,isometry]

include component hq in
theorem component_range : range (embed q hq m hm) = ker (G.euclideanDelta m hm w hw) := by
  rw [G.component_kernel q m hm w hw component,embed,range_comp,
    LinearEquiv.range,Submodule.map_top]

include component hq in
theorem quotient_value (y : Space F) {R : ℝ} (hr : 0 ≤ R) :
    value (cut (H.euclideanDelta m hm v hv) (ker (G.euclideanDelta m hm w hw))) y R =
      value (H.full q _ (pushMass_positive q hq m hm) v hv) y R := by
  have e := G.component_range q m hm w hw component hq
  unfold full
  rw [H.compressed q hq m hm v hv]
  apply le_antisymm
  · apply Budget.compare _ _ _ _ hr
    intro x
    exact ⟨⟨_,e ▸ mem_range_self (embed q hq m hm) x⟩,(embed_norm q m hm hq x).le,rfl⟩
  apply Budget.compare _ _ _ _ hr
  intro x
  obtain ⟨u,hu⟩ := (show x.val ∈ range (embed q hq m hm) by rw [e]; exact x.property)
  exact ⟨u,by rw [← embed_norm q m hm hq u,hu]; exact le_rfl,
    congrArg (H.euclideanDelta m hm v hv) hu⟩

open Filter
open scoped Topology

include component hq in
theorem component_limit (s : Space E) (y : Space F) {R : ℝ} (hr : 0 < R) :
    let D := G.euclideanDelta m hm w hw
    let L := H.euclideanDelta m hm v hv
    let Q := H.full q _ (pushMass_positive q hq m hm) v hv
    Tendsto (fun t => value (stack D L t) (WithLp.toLp 2 (s,y)) (R / |t|) ^ 2)
      (𝓝[≠] 0) (𝓝 (‖(range D)ᗮ.starProjection s‖ ^ 2 + value Q y R ^ 2)) := by
  intro D L Q
  have h := (stack_limit D L (WithLp.toLp 2 (s,y)) hr).pow 2
  rw [stack_price D L s y hr.le,G.quotient_value H q m hm w hw v hv component hq y hr.le] at h
  exact h

omit [Fintype V] in
theorem deleted_price (a : W → ℝ) (ha : ∀ i, 0 < a i) (y : Space F)
    {R : ℝ} (hr : 0 ≤ R) :
    let p := H.internal q
    value (H.full q a ha v hv) y R ^ 2 = ‖part p y‖ ^ 2 +
      value (H.surviving q a ha v hv) (keep p y) R ^ 2 := by
  intro p
  let A := H.full q a ha v hv
  let B := H.surviving q a ha v hv
  have e (u : Space W) : ‖A u - y‖ ^ 2 =
      ‖part p y‖ ^ 2 + ‖B u - keep p y‖ ^ 2 := by
    have h := SilentRows.pairing p (A u - y) (A u - y)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      map_sub,map_sub,H.silent,H.survives,zero_sub,norm_neg] at h
    exact h.symm
  apply le_antisymm
  · exact (pow_le_pow_left₀ (norm_nonneg _)
      (least A y R _ (feasible B (keep p y) R hr)) 2).trans_eq (e _)
  change ‖part p y‖ ^ 2 + value B (keep p y) R ^ 2 ≤ ‖A (fit A y R) - y‖ ^ 2
  rw [e]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
    (least B (keep p y) R _ (feasible A y R hr)) 2)

end Incidence.AffineGraph.Graph
