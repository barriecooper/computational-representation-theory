module

public import CRT.Algebraic.Affine.CycleHarmonic
public import CRT.Algebraic.Affine.WeightedEuclidean
public import CRT.Algebraic.Deformation.Lifting.OverlapHodge

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Linearized
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ}

def metricEdges (l : Edges n ℝ) (hl : ∀ e, 0 < l e) :=
  weightedCoordinates (fun e => (l e)⁻¹) (fun e => inv_pos.mpr (hl e))

/-- The actual cycle complex in orthonormal coordinates, with unit face mass. -/
def euclideanOverlap (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (filled : Bool) :
    OverlapComplex ℝ (EuclideanSpace ℝ (Fin (n+1))) (EuclideanSpace ℝ (Edge n)) ℝ where
  d₀ := (graph n).euclideanDelta m hm (fun e => (l e)⁻¹) (fun e => inv_pos.mpr (hl e))
  d₁ := (overlap (R := ℝ) n filled).d₁.comp (metricEdges l hl).symm.toLinearMap
  square := by
    apply LinearMap.ext
    intro x
    change (overlap (R := ℝ) n filled).d₁
      ((metricEdges l hl).symm ((metricEdges l hl) ((graph n).deltaOver ((weightedCoordinates m hm).symm x)))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun (overlap (R := ℝ) n filled).square _

def toEuclideanOverlap (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (filled : Bool) :
    OverlapComplex.Hom (overlap (R := ℝ) n filled) (euclideanOverlap l hl m hm filled) where
  f₀ := (weightedCoordinates m hm).toLinearMap
  f₁ := (metricEdges l hl).toLinearMap
  f₂ := LinearMap.id
  map₀ := by
    apply LinearMap.ext
    intro x
    change metricEdges l hl ((graph n).deltaOver ((weightedCoordinates m hm).symm
      (weightedCoordinates m hm x))) = metricEdges l hl ((graph n).deltaOver x)
    rw [LinearEquiv.symm_apply_apply]
  map₁ := by
    apply LinearMap.ext
    intro e
    change (overlap (R := ℝ) n filled).d₁ ((metricEdges l hl).symm (metricEdges l hl e)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

theorem euclidean_face_adjoint (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (filled : Bool) (s : ℝ) :
    LinearMap.adjoint (euclideanOverlap l hl m hm filled).d₁ s =
      metricEdges l hl (faceAdjoint l filled s) := by
  let q := metricEdges l hl
  let D := (euclideanOverlap l hl m hm filled).d₁
  let d := LinearMap.adjoint D s - q (faceAdjoint l filled s)
  have he (e : Edges n ℝ) : ⟪q e,d⟫ = 0 := by
    have hd : D (q e) = (overlap (R := ℝ) n filled).d₁ e := by
      dsimp [D, q, euclideanOverlap]
      rw [LinearEquiv.symm_apply_apply]
    change ⟪q e, LinearMap.adjoint D s - q (faceAdjoint l filled s)⟫ = 0
    rw [inner_sub_right, LinearMap.adjoint_inner_right, hd]
    dsimp [q, metricEdges]
    rw [weightedCoordinates_inner (fun i => (l i)⁻¹) (fun i => inv_pos.mpr (hl i))]
    change _ - pairing (fun i => (l i)⁻¹) e (faceAdjoint l filled s) = 0
    rw [show pairing (fun i => (l i)⁻¹) e (faceAdjoint l filled s) = _ from
      faceAdjoint_pair l e hl filled s]
    simp [mul_comm]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨e,he'⟩ := q.surjective d
  exact (congrArg (fun v => ⟪v,d⟫) he'.symm).trans (he e)

theorem euclidean_hodge_laplacian (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (filled : Bool) (e : Edges n ℝ) :
    (euclideanOverlap l hl m hm filled).hodgeLaplacian (metricEdges l hl e) =
      metricEdges l hl (edgeLaplacian l m filled e) := by
  unfold OverlapComplex.hodgeLaplacian edgeLaplacian
  rw [map_add, LinearMap.add_apply]
  apply congrArg₂ (·+·)
  · let w := fun i => (l i)⁻¹
    let hw : ∀ i, 0 < w i := fun i => inv_pos.mpr (hl i)
    change (graph n).euclideanDelta m hm w hw
      (LinearMap.adjoint ((graph n).euclideanDelta m hm w hw) (metricEdges l hl e)) = _
    rw [show LinearMap.adjoint ((graph n).euclideanDelta m hm (fun i => (l i)⁻¹)
        (fun i => inv_pos.mpr (hl i))) (metricEdges l hl e) =
        weightedCoordinates m hm ((graph n).incidenceAdjoint m (fun i => (l i)⁻¹) e) from
      (graph n).euclidean_adjoint m hm (fun i => (l i)⁻¹) (fun i => inv_pos.mpr (hl i)) e]
    simp [Graph.euclideanDelta, metricEdges]
    rfl
  · change LinearMap.adjoint (euclideanOverlap l hl m hm filled).d₁
      ((euclideanOverlap l hl m hm filled).d₁ (metricEdges l hl e)) = _
    rw [euclidean_face_adjoint]
    change metricEdges l hl (faceAdjoint l filled
      ((overlap (R := ℝ) n filled).d₁ ((metricEdges l hl).symm (metricEdges l hl e)))) = _
    rw [LinearEquiv.symm_apply_apply]

theorem euclidean_unfilled_kernel (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (e : Edges n ℝ) :
    (euclideanOverlap l hl m hm false).hodgeLaplacian (metricEdges l hl e) = 0 ↔
      e = harmonic l (total n e) := by
  rw [euclidean_hodge_laplacian, LinearEquiv.map_eq_zero_iff, cycle_harmonic_kernel l e hl m hm]

theorem euclidean_filled_kernel (l : Edges n ℝ) (hl : ∀ e, 0 < l e)
    (m : Vertices n ℝ) (hm : ∀ v, 0 < m v) (e : Edges n ℝ) :
    (euclideanOverlap l hl m hm true).hodgeLaplacian (metricEdges l hl e) = 0 ↔ e = 0 := by
  rw [euclidean_hodge_laplacian, LinearEquiv.map_eq_zero_iff, filled_laplacian_kernel l e hl m hm]

end

end Incidence.AffineGraph.Cycle
