module

public import CRT.Algebraic.Affine.SilentRows
public import CRT.Algebraic.Affine.MultipleEdgePenalty

/-! # Contract, then delete precisely the internal edge occurrences -/

@[expose] public section
noncomputable section
namespace Incidence.AffineGraph.Graph
open LinearMap Module Relative SilentRows
variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
  (G : Graph V E) (q : V → W) [DecidableEq W]
  (m : W → ℝ) (hm : ∀ i, 0 < m i) (w : E → ℝ) (hw : ∀ i, 0 < w i)

/-- The edge becomes a loop after vertex identification. -/
abbrev internal (e : E) := q (G.source e) = q (G.target e)

/-- Contract and retain only edges joining distinct blocks. -/
def reduced : Graph W {e // ¬ G.internal q e} :=
  ⟨fun e => q (G.source e.val),fun e => q (G.target e.val)⟩

/-- Ordinary weighted incidence in Euclidean coordinates before loop deletion. -/
abbrev full := (G.contract q).euclideanDelta m hm w hw
/-- Weighted incidence after removing internal occurrences. -/
abbrev surviving := (G.reduced q).euclideanDelta m hm (fun e => w e.val) (fun e => hw e.val)

omit [Fintype V] in
/-- Internal rows vanish for ordinary difference incidence. -/
theorem silent (x : Space W) :
    part (G.internal q) (G.full q m hm w hw x) = 0 := by
  obtain ⟨u,rfl⟩ := (weightedCoordinates m hm).surjective x
  unfold full
  rw [coordinates]
  ext e
  change Real.sqrt (w e.val) * (G.contract q).deltaOver u e.val = 0
  rw [G.contracted_edge_loop q _ e.property,mul_zero]

omit [Fintype V] in
/-- Restricting the full incidence to surviving rows gives the reduced incidence. -/
theorem survives (x : Space W) :
    keep (G.internal q) (G.full q m hm w hw x) = G.surviving q m hm w hw x := by
  obtain ⟨u,rfl⟩ := (weightedCoordinates m hm).surjective x
  unfold full surviving
  rw [coordinates,coordinates]
  rfl

/-- Separate the independent internal coordinates of the full normal space. -/
def discardEquiv : (range (G.full q m hm w hw))ᗮ ≃ₗ[ℝ]
    Space (Subtype (G.internal q)) × (range (G.surviving q m hm w hw))ᗮ :=
  SilentRows.split _ _ _ (G.silent q m hm w hw) (G.survives q m hm w hw)

omit [Fintype V] in
/-- Count the extra normal dimensions contributed by silent rows. -/
theorem discarded_count :
    finrank ℝ (range (G.full q m hm w hw))ᗮ = Fintype.card (Subtype (G.internal q)) +
      finrank ℝ (range (G.surviving q m hm w hw))ᗮ :=
  SilentRows.count _ _ _ (G.silent q m hm w hw) (G.survives q m hm w hw)

/-- Both ways of computing the squared error. Deleting rows subtracts
their entire observed energy, not just their part in the increment. -/
theorem balance (hq : Function.Surjective q) (a : V → ℝ) (ha : ∀ i, 0 < a i)
    (y : Space E) :
    let D := G.euclideanDelta a ha w hw
    let B := G.surviving q _ (pushMass_positive q hq a ha) w hw
    ‖(range D)ᗮ.starProjection y‖^2 + ‖(extra D (blocks q a ha)).starProjection y‖^2 =
      ‖part (G.internal q) y‖^2 + ‖(range B)ᗮ.starProjection (keep (G.internal q) y)‖^2 := by
  intro D B
  rw [← Relative.price]
  have e := congrArg (fun U : Submodule ℝ (Space E) => ‖Uᗮ.starProjection y‖^2)
    (G.retained q hq a ha w hw)
  exact e.symm.trans (SilentRows.price _ _ _
    (G.silent q _ (pushMass_positive q hq a ha) w hw)
    (G.survives q _ (pushMass_positive q hq a ha) w hw) y)

variable [DecidableEq V]

/-- The kernel of a nonnegative weighted penalty is the plane of component constants. -/
theorem penalty_plane (a : V → ℝ) (ha : ∀ i, 0 < a i) (p : E → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (G.euclideanWeightedLaplacian a ha p).ker = blocks (G.penaltyQuotientMap p) a ha := by
  ext y
  obtain ⟨x,rfl⟩ := (weightedCoordinates a ha).surjective y
  rw [kernel_multiple_edges _ _ _ _ hp,penaltyQuotient_factors]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  rintro ⟨z,h⟩
  exact ⟨z,(weightedCoordinates a ha).injective h.symm⟩

end Incidence.AffineGraph.Graph
