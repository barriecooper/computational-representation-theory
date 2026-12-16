module

public import CRT.Algebraic.Affine.FoldCompression
public import CRT.Algebraic.Affine.WeightedEuclidean
public import CRT.Algebraic.Deformation.Lifting.MovingBoundary
public import CRT.Algebraic.Deformation.PortJet

/-! # The equality plane in weighted signal coordinates -/

@[expose] public section
noncomputable section
namespace Incidence.AffineGraph
open LinearMap Module Graph
open scoped RealInnerProductSpace
variable {V W : Type} [Fintype V] (q : V → W)
  (m : V → ℝ) (hm : ∀ i, 0 < m i)

def liftBlocks := (weightedCoordinates m hm).toLinearMap.comp (PortJet.copy ℝ ℝ q)

abbrev blocks := range (liftBlocks q m hm)

theorem equal_labels (x : V → ℝ) :
    weightedCoordinates m hm x ∈ blocks q m hm ↔ ∀ i j, q i = q j → x i = x j := by
  constructor
  · rintro ⟨u,e⟩ i j h
    have t : u ∘ q = x := (weightedCoordinates m hm).injective e
    rw [← t]
    exact congrArg u h
  · classical
    intro h
    let u (w : W) := if a : ∃ v, q v = w then x a.choose else 0
    refine ⟨u,congrArg (weightedCoordinates m hm) (show u ∘ q = x from ?_)⟩
    funext v
    have a : ∃ i, q i = q v := ⟨v,rfl⟩
    simp only [Function.comp_apply,u,dite_eq_left a]
    exact h _ _ a.choose_spec

theorem block_dim [Fintype W] (onto : Function.Surjective q) :
    finrank ℝ (blocks q m hm) = Fintype.card W := by
  have inj : Function.Injective (liftBlocks q m hm) := by
    intro x y h
    have e : x ∘ q = y ∘ q := (weightedCoordinates m hm).injective h
    exact funext fun w => by obtain ⟨v,rfl⟩ := onto w; exact congrFun e v
  rw [← (LinearEquiv.ofInjective _ inj).finrank_eq,finrank_pi]

/-- Use the vertex part of graph averaging, with no edge hypotheses. -/
def vertexMap : (⟨Empty.elim,Empty.elim⟩ : Graph V Empty).Map
    (⟨Empty.elim,Empty.elim⟩ : Graph W Empty) :=
  ⟨q,_root_.id,fun e => e.elim,fun e => e.elim⟩

variable [DecidableEq W] [Fintype W]

theorem block_project (x : V → ℝ) :
    (blocks q m hm).starProjection (weightedCoordinates m hm x) =
      weightedCoordinates m hm ((vertexMap q).average m x ∘ q) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨(vertexMap q).average m x,rfl⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨u,rfl⟩
  change ⟪weightedCoordinates m hm (u ∘ q),_⟫ = 0
  rw [inner_sub_right,weightedCoordinates_inner,weightedCoordinates_inner,
    ← pushMass_pairing]
  exact sub_eq_zero.mpr ((vertexMap q).adjoint m hm u x).symm

theorem block_error (x : V → ℝ) :
    ‖(blocks q m hm)ᗮ.starProjection (weightedCoordinates m hm x)‖^2 =
    ∑ i, m i * (x i - (vertexMap q).average m x (q i))^2 := by
  rw [Submodule.starProjection_orthogonal_val,block_project,← map_sub,
    ← real_inner_self_eq_norm_sq,weightedCoordinates_inner]
  exact Finset.sum_congr rfl fun i => by simp [pow_two,mul_assoc]

end Incidence.AffineGraph
