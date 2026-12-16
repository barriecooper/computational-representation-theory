module

public import CRT.Algebraic.Affine.BlockPlane

/-! # Vertex identification with the original oriented edge space -/

@[expose] public section
noncomputable section
namespace Incidence.AffineGraph.Graph
open LinearMap Module Relative
open scoped RealInnerProductSpace
variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
  (G : Graph V E) (q : V → W) (hq : Function.Surjective q)
  (m : V → ℝ) (hm : ∀ i, 0 < m i) (w : E → ℝ) (hw : ∀ i, 0 < w i)

theorem coordinates (x : V → ℝ) :
    G.euclideanDelta m hm w hw (weightedCoordinates m hm x) =
      weightedCoordinates w hw (G.deltaOver x) := by simp [euclideanDelta]

/-- Connectivity inside each fibre suffices, even if the whole graph
is disconnected. Paths may pass through other blocks. -/
def joins (a b : V) := ∃ e, G.source e = a ∧ G.target e = b

omit [Fintype V] [Fintype E] in
theorem constant (x : V → ℝ) (h : G.deltaOver x = 0) (a b : V)
    (p : Relation.EqvGen G.joins a b) : x a = x b := by
  induction p with
  | rel i j e =>
    obtain ⟨t,rfl,rfl⟩ := e
    exact (sub_eq_zero.mp (congrFun h t)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

omit [Fintype W] in
theorem parallel_kernel (paths : ∀ a b, q a = q b → Relation.EqvGen G.joins a b) :
    ker (G.euclideanDelta m hm w hw) ≤ blocks q m hm := by
  intro y h
  obtain ⟨x,rfl⟩ := (weightedCoordinates m hm).surjective y
  rw [mem_ker,G.coordinates] at h
  have e := (weightedCoordinates w hw).injective (h.trans (map_zero _).symm)
  exact (equal_labels q m hm x).mpr fun a b he => G.constant x e a b (paths a b he)

include hq in
theorem new_count (paths : ∀ a b, q a = q b → Relation.EqvGen G.joins a b) :
    finrank ℝ (extra (G.euclideanDelta m hm w hw) (blocks q m hm)) + Fintype.card W =
      Fintype.card V := by
  have a := dimension (G.euclideanDelta m hm w hw) (blocks q m hm)
  have h := G.parallel_kernel q m hm w hw paths
  have e : (blocks q m hm ⊓ ker (G.euclideanDelta m hm w hw)) =
      ker (G.euclideanDelta m hm w hw) := inf_eq_right.mpr h
  rw [e,block_dim q m hm hq,finrank_euclideanSpace] at a
  exact Nat.add_right_cancel a

variable [DecidableEq W]

/-- Whiten both vertex metrics before copying. The sum of masses
makes this injection isometric. -/
def embed := (liftBlocks q m hm).comp
  (weightedCoordinates (pushMass q m) (pushMass_positive q hq m hm)).symm.toLinearMap

theorem embed_apply (x : W → ℝ) :
    embed q hq m hm (weightedCoordinates _ (pushMass_positive q hq m hm) x) =
      weightedCoordinates m hm (x ∘ q) := by
  simp [embed,liftBlocks,PortJet.copy]

theorem isometry (x y : EuclideanSpace ℝ W) :
    ⟪embed q hq m hm x,embed q hq m hm y⟫ = ⟪x,y⟫ := by
  obtain ⟨x,rfl⟩ := (weightedCoordinates _ (pushMass_positive q hq m hm)).surjective x
  obtain ⟨y,rfl⟩ := (weightedCoordinates _ (pushMass_positive q hq m hm)).surjective y
  rw [embed_apply,embed_apply,weightedCoordinates_inner,weightedCoordinates_inner,pushMass_pairing]

theorem compressed :
    (G.contract q).euclideanDelta _ (pushMass_positive q hq m hm) w hw =
      (G.euclideanDelta m hm w hw).comp (embed q hq m hm) := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (weightedCoordinates _ (pushMass_positive q hq m hm)).surjective x
  rw [comp_apply,embed_apply,coordinates,coordinates,contract_delta]

theorem retained :
    range ((G.contract q).euclideanDelta _ (pushMass_positive q hq m hm) w hw) =
      (blocks q m hm).map (G.euclideanDelta m hm w hw) := by
  rw [G.compressed q hq m hm w hw,range_comp,embed,range_comp,LinearEquiv.range,Submodule.map_top]

theorem block_laplacian :
    let L := G.euclideanDelta m hm w hw
    let B := (G.contract q).euclideanDelta _ (pushMass_positive q hq m hm) w hw
    (adjoint B).comp B =
      (adjoint (embed q hq m hm)).comp (((adjoint L).comp L).comp (embed q hq m hm)) := by
  dsimp only
  rw [compressed,adjoint_comp]
  rfl

end Incidence.AffineGraph.Graph
