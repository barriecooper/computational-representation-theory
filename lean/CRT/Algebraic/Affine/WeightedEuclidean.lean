module

public import CRT.Algebraic.Affine.GraphEnergy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Incidence.AffineGraph

open scoped RealInnerProductSpace

noncomputable section

/-- Multiplication by square roots sends the weighted coordinate pairing
to the standard Euclidean pairing. -/
def weightedCoordinates {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (I → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ I where
  toFun x := WithLp.toLp 2 (fun i => Real.sqrt (w i) * x i)
  invFun y i := y i / Real.sqrt (w i)
  left_inv x := by
    funext i
    change Real.sqrt (w i) * x i / Real.sqrt (w i) = x i
    field_simp [(Real.sqrt_pos.2 (hw i)).ne']
  right_inv y := by
    ext i
    change Real.sqrt (w i) * (y i / Real.sqrt (w i)) = y i
    field_simp [(Real.sqrt_pos.2 (hw i)).ne']
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; change _ * (c * x i) = c * (_ * x i); ring

theorem weightedCoordinates_inner {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (x y : I → ℝ) :
    ⟪weightedCoordinates w hw x, weightedCoordinates w hw y⟫ = pairing w x y := by
  rw [PiLp.inner_apply]
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  change (Real.sqrt (w i) * y i) * (Real.sqrt (w i) * x i) = w i * x i * y i
  calc
    _ = (Real.sqrt (w i))^2 * x i * y i := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i).le]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (m : V → ℝ) (hm : ∀ v, 0 < m v) (w : E → ℝ) (hw : ∀ e, 0 < w e)

def Graph.euclideanDelta : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ E :=
  (weightedCoordinates w hw).toLinearMap.comp
    (G.deltaOver.comp (weightedCoordinates m hm).symm.toLinearMap)

theorem Graph.euclidean_adjoint [DecidableEq V] (y : E → ℝ) :
    LinearMap.adjoint (G.euclideanDelta m hm w hw) (weightedCoordinates w hw y) =
      weightedCoordinates m hm (G.incidenceAdjoint m w y) := by
  classical
  let D := G.euclideanDelta m hm w hw
  let p := weightedCoordinates m hm
  let q := weightedCoordinates w hw
  let d := LinearMap.adjoint D (q y) - p (G.incidenceAdjoint m w y)
  have hx (u : V → ℝ) : ⟪p u, d⟫ = 0 := by
    have he : D (p u) = q (G.deltaOver u) := by simp [D, p, q, Graph.euclideanDelta]
    change ⟪p u, LinearMap.adjoint D (q y) - p (G.incidenceAdjoint m w y)⟫ = 0
    rw [inner_sub_right, LinearMap.adjoint_inner_right, he, weightedCoordinates_inner,
      weightedCoordinates_inner, G.adjoint_pairing m w (fun v => (hm v).ne'), sub_self]
  have hz : d = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    obtain ⟨u,hu⟩ := p.surjective d
    calc
      ⟪d,d⟫ = ⟪p u,d⟫ := congrArg (fun v => ⟪v,d⟫) hu.symm
      _ = 0 := hx u
  exact sub_eq_zero.mp hz

theorem Graph.euclidean_laplacian [DecidableEq V] (u : V → ℝ) :
    LinearMap.adjoint (G.euclideanDelta m hm w hw)
      (G.euclideanDelta m hm w hw (weightedCoordinates m hm u)) =
      weightedCoordinates m hm (G.laplacian m w u) := by
  have he : G.euclideanDelta m hm w hw (weightedCoordinates m hm u) =
      weightedCoordinates w hw (G.deltaOver u) := by simp [Graph.euclideanDelta]
  rw [he, G.euclidean_adjoint]
  rfl

end

end Incidence.AffineGraph
