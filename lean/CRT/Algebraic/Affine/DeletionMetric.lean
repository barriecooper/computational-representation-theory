module

public import CRT.Algebraic.Affine.GraphPenaltyRelation

@[expose] public section

namespace Incidence.AffineGraph.Graph

open scoped BigOperators RealInnerProductSpace
open Filter

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

theorem delete_laplacian (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (w : E → ℝ) (i : E) (x : V → ℝ) :
    G.laplacian m (Function.update w i 0) x =
      (G.delete i).laplacian m (fun e => w e.val) x := by
  let d := G.laplacian m (Function.update w i 0) x -
    (G.delete i).laplacian m (fun e => w e.val) x
  apply sub_eq_zero.mp
  apply (pairing_self_zero m d hm).mp
  change pairing m d (_-_) = 0
  rw [pairing_sub_right,laplacian,laplacian,G.adjoint_pairing m _ (fun v => (hm v).ne'),
    (G.delete i).adjoint_pairing m _ (fun v => (hm v).ne')]
  apply sub_eq_zero.mpr
  unfold pairing
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self,zero_mul,zero_mul,add_zero]
  have hw : (∑ e ∈ Finset.univ.erase i, Function.update w i 0 e * G.deltaOver d e * G.deltaOver x e) =
      ∑ e ∈ Finset.univ.erase i, w e * G.deltaOver d e * G.deltaOver x e := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hw,← Finset.filter_ne', ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rfl

theorem delete_operator_actual (m : V → ℝ) (hm : ∀ v, 0 < m v) (w : E → ℝ) (i : E) :
    G.euclideanWeightedLaplacian m hm (Function.update w i 0) =
      (G.delete i).euclideanWeightedLaplacian m hm (fun e => w e.val) := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (weightedCoordinates m hm).surjective v
  rw [G.euclideanWeightedLaplacian_apply,(G.delete i).euclideanWeightedLaplacian_apply,G.delete_laplacian m hm]

theorem deletion_limit_actual_operator (m : V → ℝ) (hm : ∀ v, 0 < m v) (w : E → ℝ) (i : E)
    (hi : G.source i ≠ G.target i) :
    Tendsto (fun t : ℝ => (G.euclideanWeightedLaplacian m hm (Function.update w i t)).toContinuousLinearMap)
      (nhds 0) (nhds ((G.delete i).euclideanWeightedLaplacian m hm (fun e => w e.val)).toContinuousLinearMap) := by
  rw [← G.delete_operator_actual m hm w i]
  exact G.deletion_operator_limit m hm w i hi

theorem endpoint_projection_distance (m : V → ℝ) (hm : ∀ v, 0 < m v) (i : E)
    (hi : G.source i ≠ G.target i) (x : V → ℝ) :
    ‖weightedCoordinates m hm x-(G.edgeConstraint m hm i).starProjection
        (weightedCoordinates m hm x)‖^2 =
      (G.deltaOver x i)^2 / ((m (G.target i))⁻¹+(m (G.source i))⁻¹) := by
  let γ := G.deltaOver (G.edgeNormal m i) i
  have hγ : γ = (m (G.target i))⁻¹+(m (G.source i))⁻¹ := G.edgeNormal_discrepancy m i hi
  have hg : 0 < γ := by rw [hγ]; exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  have hn : ‖weightedCoordinates m hm (G.edgeNormal m i)‖^2 = γ := by
    rw [← real_inner_self_eq_norm_sq, weightedCoordinates_inner,
      G.edgeNormal_pair m (fun v => (hm v).ne')]
  rw [G.coordinate_projection m hm i hi, ← map_sub,equalEndpointProjection,sub_sub_cancel,
    map_smul,norm_smul,mul_pow, hn]
  change ‖G.deltaOver x i/γ‖^2*γ = _
  rw [← hγ,Real.norm_eq_abs,sq_abs]
  field_simp [hg.ne']

end

end Incidence.AffineGraph.Graph
