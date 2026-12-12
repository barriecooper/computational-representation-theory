module

public import CRT.Algebraic.Affine.PenaltyOperator
public import CRT.Algebraic.Affine.WeightedEuclidean
public import CRT.Algebraic.Deformation.Lifting.PenaltyMinimum

@[expose] public section

namespace Incidence.AffineGraph.Graph

open Linearized.OperatorRelation
open scoped RealInnerProductSpace
open Filter

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)
  (m : V → ℝ) (hm : ∀ v, 0 < m v)

def diagonal (w : E → ℝ) : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun x := WithLp.toLp 2 fun i => w i*x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; change _ * (c * x i) = c * (_ * x i); ring

omit [DecidableEq E] in
private theorem diagonal_pairing (w : E → ℝ) (x y : EuclideanSpace ℝ E) :
    ⟪x,diagonal w y⟫ = pairing w (fun i => x i) (fun i => y i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change w i * y i * x i = w i * x i * y i
  ring

abbrev unitDelta := G.euclideanDelta m hm (fun _ => 1) (fun _ => zero_lt_one)

def euclideanWeightedLaplacian (w : E → ℝ) : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  let D := G.unitDelta m hm
  (LinearMap.adjoint D).comp ((diagonal w).comp D)

omit [DecidableEq V] [DecidableEq E] in
private theorem unitDelta_apply (x : V → ℝ) (i : E) :
    G.unitDelta m hm (weightedCoordinates m hm x) i = G.deltaOver x i := by
  have he : G.unitDelta m hm (weightedCoordinates m hm x) =
        weightedCoordinates (fun _ => 1) (fun _ => zero_lt_one) (G.deltaOver x) := by
    simp [unitDelta, euclideanDelta]
  rw [he]
  change Real.sqrt 1 * G.deltaOver x i = _
  simp

omit [DecidableEq E] in
theorem euclideanWeightedLaplacian_apply (w : E → ℝ) (x : V → ℝ) :
    G.euclideanWeightedLaplacian m hm w (weightedCoordinates m hm x) =
      weightedCoordinates m hm (G.laplacian m w x) := by
  let p := weightedCoordinates m hm
  let D := G.unitDelta m hm
  let d := G.euclideanWeightedLaplacian m hm w (p x) - p (G.laplacian m w x)
  have h (u : V → ℝ) : ⟪p u,d⟫ = 0 := by
    change ⟪p u, LinearMap.adjoint D (diagonal w (D (p x))) - p (G.laplacian m w x)⟫ = 0
    rw [inner_sub_right, LinearMap.adjoint_inner_right, diagonal_pairing, weightedCoordinates_inner,
      Graph.laplacian, G.adjoint_pairing m w (fun v => (hm v).ne')]
    simp only [D, p, G.unitDelta_apply m hm, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨u,hu⟩ := p.surjective d
  exact (congrArg (fun v => ⟪v,d⟫) hu.symm).trans (h u)

omit [DecidableEq V] [DecidableEq E] in
theorem euclideanWeightedLaplacian_symmetric (w : E → ℝ) (x y : EuclideanSpace ℝ V) :
    ⟪x,G.euclideanWeightedLaplacian m hm w y⟫ =
      ⟪G.euclideanWeightedLaplacian m hm w x,y⟫ := by
  let D := G.unitDelta m hm
  change ⟪x,LinearMap.adjoint D (diagonal w (D y))⟫ =
    ⟪LinearMap.adjoint D (diagonal w (D x)),y⟫
  rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left, diagonal_pairing,
    real_inner_comm (D y) (diagonal w (D x)), diagonal_pairing, pairing_symm]

def edgeConstraint (i : E) : Submodule ℝ (EuclideanSpace ℝ V) :=
  (LinearMap.proj (R := ℝ) i |>.comp (G.deltaOver.comp (weightedCoordinates m hm).symm.toLinearMap)).ker

theorem coordinate_projection (i : E) (hi : G.source i ≠ G.target i) (x : V → ℝ) :
    (G.edgeConstraint m hm i).starProjection (weightedCoordinates m hm x) =
      weightedCoordinates m hm (G.equalEndpointProjection m i x) := by
  let p := weightedCoordinates m hm
  let K := G.edgeConstraint m hm i
  have he (u : V → ℝ) : p u ∈ K ↔ G.deltaOver u i = 0 := by
    change G.deltaOver (p.symm (p u)) i = 0 ↔ _
    rw [LinearEquiv.symm_apply_apply]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((he _).mpr (G.equalEndpoint_projection m hm i hi x))
  intro y hy
  obtain ⟨u,rfl⟩ := p.surjective y
  rw [← map_sub, real_inner_comm (p u), weightedCoordinates_inner]
  exact G.equalEndpoint_orthogonal m hm i x u ((he _).mp hy)

theorem euclidean_penalty (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i) (t : ℝ) :
    G.euclideanWeightedLaplacian m hm (Function.update w i t) =
      penalty (G.edgeConstraint m hm i) (G.euclideanWeightedLaplacian m hm (Function.update w i 0))
        (t * G.deltaOver (G.edgeNormal m i) i) := by
  let p := weightedCoordinates m hm
  let K := G.edgeConstraint m hm i
  let γ := G.deltaOver (G.edgeNormal m i) i
  have hγ : 0 < γ := by
    dsimp [γ]
    rw [G.edgeNormal_discrepancy m i hi]
    exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  ext y : 1
  obtain ⟨x,rfl⟩ := p.surjective y
  change G.euclideanWeightedLaplacian m hm (Function.update w i t) (p x) =
    G.euclideanWeightedLaplacian m hm (Function.update w i 0) (p x) +
      (t*γ) • Kᗮ.starProjection (p x)
  rw [G.euclideanWeightedLaplacian_apply, G.euclideanWeightedLaplacian_apply,
    G.laplacian_update m hm, map_add, map_smul, Submodule.starProjection_orthogonal_val,
    G.coordinate_projection m hm i hi]
  rw [← map_sub, equalEndpointProjection, sub_sub_cancel, map_smul, smul_smul]
  congr 2
  change t * G.deltaOver x i = t * γ * (G.deltaOver x i / γ)
  field_simp [hγ.ne']

theorem graph_penalty_limit (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i)
    (z : Phase (EuclideanSpace ℝ V)) :
    Tendsto (fun t : ℝ => (graphSubmodule
      (G.euclideanWeightedLaplacian m hm (Function.update w i t))).starProjection z)
      atTop
      (nhds ((constrainedGraph (G.edgeConstraint m hm i)
        (G.euclideanWeightedLaplacian m hm (Function.update w i 0))).starProjection z)) := by
  have hh := fun t => congrArg (fun A => (graphSubmodule A).starProjection z)
    (G.euclidean_penalty m hm w i hi t)
  rw [funext hh]
  have hγ : 0 < G.deltaOver (G.edgeNormal m i) i := by
    rw [G.edgeNormal_discrepancy m i hi]
    exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  exact (penalty_projection_limit _ _ (G.euclideanWeightedLaplacian_symmetric m hm _) z).comp
    ((tendsto_mul_const_atTop_of_pos hγ).2 tendsto_id)

theorem graph_penalty_operator_limit (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i) :
    Tendsto (fun t : ℝ => (graphSubmodule
      (G.euclideanWeightedLaplacian m hm (Function.update w i t))).starProjection)
      atTop
      (nhds (constrainedGraph (G.edgeConstraint m hm i)
        (G.euclideanWeightedLaplacian m hm (Function.update w i 0))).starProjection) := by
  have hh := fun t => congrArg (fun A => (graphSubmodule A).starProjection)
    (G.euclidean_penalty m hm w i hi t)
  rw [funext hh]
  have hγ : 0 < G.deltaOver (G.edgeNormal m i) i := by
    rw [G.edgeNormal_discrepancy m i hi]
    exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  exact (penalty_operator_limit _ _ (G.euclideanWeightedLaplacian_symmetric m hm _)).comp
    ((tendsto_mul_const_atTop_of_pos hγ).2 tendsto_id)

theorem graph_constrained_attains (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i)
    (x f : V → ℝ) :
    (reactionSystem (G.edgeConstraint m hm i)
        (G.euclideanWeightedLaplacian m hm (Function.update w i 0))).Attains
        (weightedCoordinates m hm x) (weightedCoordinates m hm f) ↔
      (∃ y : {u : V // u ≠ G.target i} → ℝ, x = y ∘ G.mergeEndpoints i hi) ∧
      ∀ y : {u : V // u ≠ G.target i} → ℝ,
        pairing m (y ∘ G.mergeEndpoints i hi)
          (f-G.laplacian m (Function.update w i 0) x) = 0 := by
  let p := weightedCoordinates m hm
  let K := G.edgeConstraint m hm i
  have he (v : V → ℝ) : p v ∈ K ↔ G.deltaOver v i = 0 := by
    change G.deltaOver (p.symm (p v)) i = 0 ↔ _
    rw [LinearEquiv.symm_apply_apply]
  rw [reaction_attains, he, G.equalEndpoint_iff_pullback i hi,
    G.euclideanWeightedLaplacian_apply, ← map_sub]
  apply and_congr_right
  intro _
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h y
    have hy : p (y ∘ G.mergeEndpoints i hi) ∈ K :=
      (he _).mpr ((G.equalEndpoint_iff_pullback i hi _).mpr ⟨y,rfl⟩)
    have hr := h _ hy
    rwa [weightedCoordinates_inner] at hr
  · intro h v hv
    obtain ⟨u,rfl⟩ := p.surjective v
    obtain ⟨y,rfl⟩ := (G.equalEndpoint_iff_pullback i hi _).mp ((he _).mp hv)
    rw [weightedCoordinates_inner]
    exact h y


theorem graph_constrained_compression (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i)
    (x : {v : V // v ≠ G.target i} → ℝ) (f : V → ℝ) :
    let q := G.mergeEndpoints i hi
    (reactionSystem (G.edgeConstraint m hm i)
      (G.euclideanWeightedLaplacian m hm (Function.update w i 0))).Attains
        (weightedCoordinates m hm (x ∘ q)) (weightedCoordinates m hm f) ↔
      ∀ y : {v : V // v ≠ G.target i} → ℝ,
        pairing m (y ∘ q) f =
          pairing (pushMass q m) y ((G.contract q).laplacian (pushMass q m)
            (Function.update w i 0) x) := by
  intro q
  rw [G.graph_constrained_attains m hm w i hi]
  constructor
  · intro h y
    have he := h.2 y
    rw [pairing_sub_right] at he
    rw [G.contract_laplacian_pairing q (G.mergeEndpoints_surjective i hi) m hm]
    exact sub_eq_zero.mp he
  · intro h
    refine ⟨⟨x,rfl⟩, fun y => ?_⟩
    rw [pairing_sub_right, sub_eq_zero]
    have hy := h y
    rw [G.contract_laplacian_pairing q (G.mergeEndpoints_surjective i hi) m hm] at hy
    exact hy

theorem graph_rayleigh_penalty_minimum (w : E → ℝ) (i : E)
    (hi : G.source i ≠ G.target i)
    (S : Set (EuclideanSpace ℝ V)) (hS : IsCompact S) (x₀ : EuclideanSpace ℝ V)
    (hx : x₀ ∈ S) (hk : x₀ ∈ G.edgeConstraint m hm i)
    (hmin : ∀ x ∈ S, x ∈ G.edgeConstraint m hm i →
      ⟪x₀,G.euclideanWeightedLaplacian m hm (Function.update w i 0) x₀⟫ ≤
        ⟪x,G.euclideanWeightedLaplacian m hm (Function.update w i 0) x⟫) :
    let L := fun t => G.euclideanWeightedLaplacian m hm (Function.update w i t)
    ∃ u : ℝ → EuclideanSpace ℝ V, (∀ t, u t ∈ S) ∧
      (∀ t x, x ∈ S → ⟪u t,L t (u t)⟫ ≤ ⟪x,L t x⟫) ∧
      Tendsto (fun t => ⟪u t,L t (u t)⟫) atTop (nhds ⟪x₀,L 0 x₀⟫) := by
  intro L
  let γ := G.deltaOver (G.edgeNormal m i) i
  let B := L 0
  let K := G.edgeConstraint m hm i
  have hγ : 0 < γ := by
    dsimp [γ]
    rw [G.edgeNormal_discrepancy m i hi]
    exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  obtain ⟨u,hu,hmn,hlim⟩ := Linearized.rayleigh_penalty_minimum S hS K B x₀ hx hk hmin
  have he (t : ℝ) : L t = penalty K B (t*γ) := G.euclidean_penalty m hm w i hi t
  refine ⟨fun t => u (t*γ),fun t => hu _,fun t x hx' => ?_,?_⟩
  · rw [he]
    exact hmn _ x hx'
  · have hf : Tendsto (fun t : ℝ => t*γ) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hγ).2 tendsto_id
    have hc := hlim.comp hf
    exact hc.congr' (Eventually.of_forall fun t => by change _ = ⟪u (t*γ),L t (u (t*γ))⟫; rw [he]; rfl)


theorem deletion_operator_norm (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i) (t : ℝ) :
    let L := fun t => (G.euclideanWeightedLaplacian m hm (Function.update w i t)).toContinuousLinearMap
    ‖L t-L 0‖ ≤ ‖t * G.deltaOver (G.edgeNormal m i) i‖ := by
  intro L
  let K := G.edgeConstraint m hm i
  let c := t * G.deltaOver (G.edgeNormal m i) i
  have he : L t-L 0 = c • Kᗮ.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change G.euclideanWeightedLaplacian m hm (Function.update w i t) x -
      G.euclideanWeightedLaplacian m hm (Function.update w i 0) x = c • Kᗮ.starProjection x
    rw [G.euclidean_penalty m hm w i hi t]
    change _ + c • Kᗮ.starProjection x - _ = _
    abel
  rw [he,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) Kᗮ.starProjection_norm_le

theorem deletion_operator_limit (w : E → ℝ) (i : E) (hi : G.source i ≠ G.target i) :
    Tendsto (fun t => (G.euclideanWeightedLaplacian m hm (Function.update w i t)).toContinuousLinearMap)
      (nhds 0) (nhds (G.euclideanWeightedLaplacian m hm (Function.update w i 0)).toContinuousLinearMap) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (G.deletion_operator_norm m hm w i hi)
  exact ((continuous_id.mul continuous_const).norm).tendsto' _ _ (by simp)


end

end Incidence.AffineGraph.Graph
