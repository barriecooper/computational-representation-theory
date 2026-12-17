module

public import CRT.Examples.Representations.Unfolding.SquareForest
public import CRT.Algebraic.Affine.BlockPlane

/-! # Repeated gain labels on an actual output-rooted multiplication forest -/

@[expose] public section
noncomputable section
namespace Incidence.SquareForest
open AffineGraph LinearMap Relative Module
open scoped RealInnerProductSpace
variable {n : ℕ} {W : Type} (q : Fin n → W)
  (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (x k : ℝ)

/-- Change coordinates on both actual gain slots and readouts. -/
def response :=
  (weightedCoordinates m hm).toLinearMap.comp
    ((gains n x k).comp (weightedCoordinates m hm).symm.toLinearMap)

theorem response_apply (z : EuclideanSpace ℝ (Fin n)) :
    response m hm x k z = x^2 • z := by
  obtain ⟨u,rfl⟩ := (weightedCoordinates m hm).surjective z
  have e : gains n x k u = x^2 • u := funext fun j =>
    (gains_apply x k u j).trans (mul_comm _ _)
  simp [response,e]

theorem equality_bank :
    (blocks q m hm).map (response m hm x k) =
    range ((weightedCoordinates m hm).toLinearMap.comp
      ((gains n x k).comp (PortJet.copy ℝ ℝ q))) := by
  rw [← range_comp]
  congr 1
  apply LinearMap.ext
  intro u
  simp [response,liftBlocks]

theorem sensitivity (hx : x ≠ 0) (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    S.map (response m hm x k) = S := by
  ext z
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [response_apply]
    exact S.smul_mem _ h
  intro h
  exact ⟨(x^2)⁻¹ • z,S.smul_mem _ h,by rw [response_apply,smul_inv_smul₀ (pow_ne_zero _ hx)]⟩

theorem new_space (hx : x ≠ 0) :
    extra (response m hm x k) (blocks q m hm) = (blocks q m hm)ᗮ := by
  have e := sensitivity m hm x k hx ⊤
  rw [Submodule.map_top] at e
  unfold extra
  rw [e,sensitivity m hm x k hx,top_inf_eq]

theorem count [Fintype W] (onto : Function.Surjective q) (hx : x ≠ 0) :
    finrank ℝ (extra (response m hm x k) (blocks q m hm)) + Fintype.card W = n := by
  rw [new_space q m hm x k hx,← block_dim q m hm onto,add_comm,
    Submodule.finrank_add_finrank_orthogonal,finrank_euclideanSpace,Fintype.card_fin]

theorem insensitive : extra (response m hm 0 k) (blocks q m hm) = ⊥ := by
  rw [preserved,show ker (response m hm 0 k) = ⊤ from
    ker_eq_top.mpr (LinearMap.ext fun z => by simp [response_apply]),sup_top_eq]

theorem variance [Fintype W] [DecidableEq W] (hx : x ≠ 0) (y : Fin n → ℝ) :
    ‖(extra (response m hm x k) (blocks q m hm)).starProjection
      (weightedCoordinates m hm y)‖^2 =
      ∑ i, m i * (y i - (vertexMap q).average m y (q i))^2 := by
  have e := congrArg (fun A : Submodule ℝ (EuclideanSpace ℝ (Fin n)) =>
    ‖A.starProjection (weightedCoordinates m hm y)‖^2) (new_space q m hm x k hx)
  exact e.trans (block_error q m hm y)

end Incidence.SquareForest
