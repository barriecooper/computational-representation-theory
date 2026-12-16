module

public import CRT.Algebraic.Deformation.ObstructionRepair

/-! # Exact gain from relaxing ties in a weighted response problem -/

@[expose] public section

namespace Incidence.SemanticEnergy
open AffineGraph AffineGraph.Graph
noncomputable section

variable {V W E F : Type} [Fintype E]
  (J : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (L : (W → ℝ) →ₗ[ℝ] (E → ℝ))
  (w : E → ℝ) (hw : ∀ e, 0 < w e)

/-- The correction is the projection of the coarse residual onto the
fine image. It lies in the orthogonal complement of the tied image. -/
structure Gain (r d : E → ℝ) : Prop where
  attainable : d ∈ J.range
  perpendicular : ∀ x, pairing w (L x) d = 0
  projected : ∀ u, pairing w (J u) (r-d) = 0

include hw in
theorem gain_exists (nested : L.range ≤ J.range) (r : E → ℝ)
    (orth : ∀ x, pairing w (L x) r = 0) :
    ∃! d, Gain J L w r d := by
  obtain ⟨u,h⟩ := repair J w hw r
  refine ⟨J u,⟨⟨u,rfl⟩,?_,h⟩,?_⟩
  · intro x
    obtain ⟨v,hv⟩ := nested (show L x ∈ L.range from ⟨x,rfl⟩)
    have e := h v
    rw [hv,pairing_sub_right,orth,zero_sub,neg_eq_zero] at e
    exact e
  intro d hd
  obtain ⟨v,rfl⟩ := hd.attainable
  exact ((minimum J w hw r u h v).2.mp
    (le_antisymm (minimum J w hw r u h v).1 (minimum J w hw r v hd.projected u).1)).symm

variable {J L w} {r d : E → ℝ}

theorem Gain.identity (g : Gain J L w r d) :
    pairing w r r = pairing w (r-d) (r-d) + pairing w d d := by
  obtain ⟨u,rfl⟩ := g.attainable
  have h := pairing_pythagoras w (r-J u) (J u)
    ((pairing_symm _ _ _).trans (g.projected u))
  rwa [sub_add_cancel] at h

include hw in
theorem Gain.zero_iff (g : Gain J L w r d) :
    pairing w d d = 0 ↔ ∀ u, pairing w (J u) r = 0 := by
  rw [pairing_self_zero _ _ hw]
  constructor
  · rintro rfl u
    simpa using g.projected u
  intro h
  obtain ⟨u,rfl⟩ := g.attainable
  have e := g.projected u
  rw [pairing_sub_right,h,zero_sub,neg_eq_zero] at e
  exact (pairing_self_zero _ _ hw).mp e

include hw in
/-- A single trial response gives a computable lower bound on improvement.
The inequality is sharp for the projected correction itself. -/
theorem Gain.test (g : Gain J L w r d) (u : V → ℝ) :
    pairing w (J u) r ^ 2 ≤ pairing w (J u) (J u) * pairing w d d := by
  have e := g.projected u
  rw [pairing_sub_right,sub_eq_zero] at e
  rw [e,← weightedCoordinates_inner w hw,← weightedCoordinates_inner w hw,
    ← weightedCoordinates_inner w hw]
  simpa [real_inner_self_eq_norm_sq,pow_two] using
    (real_inner_mul_inner_self_le (weightedCoordinates w hw (J u))
      (weightedCoordinates w hw d))

variable {A B : Type} [Fintype F] [DecidableEq F]
  {G : Graph E A} {H : Graph F B} (q : G.Map H)
  (K : (W → ℝ) →ₗ[ℝ] (F → ℝ))

include hw in
theorem copied_gain
    (comm : ∀ x, L x = K x ∘ q.vertex) (nested : L.range ≤ J.range)
    (y : F → ℝ) (x : W → ℝ)
    (opt : ∀ z, pairing (pushMass q.vertex w) (K z) (y-K x) = 0) :
    ∃ d, Gain J L w ((y-K x) ∘ q.vertex) d ∧
      pairing (pushMass q.vertex w) (y-K x) (y-K x) =
        pairing w (y ∘ q.vertex - (L x + d)) (y ∘ q.vertex - (L x + d)) + pairing w d d ∧
      (pairing w d d = 0 ↔ ∀ u,
        pairing (pushMass q.vertex w) (q.average w (J u)) (y-K x) = 0) := by
  have h (z) : pairing w (L z) ((y-K x) ∘ q.vertex) = 0 := by
    rw [comm,← pushMass_pairing,opt]
  obtain ⟨d,g,_⟩ := gain_exists J L w hw nested _ h
  refine ⟨d,g,?_,?_⟩
  · rw [pushMass_pairing,g.identity,comm,← sub_sub]
    rfl
  rw [g.zero_iff hw]
  apply forall_congr'
  intro u
  rw [pairing_symm,pairing_symm (pushMass _ _),q.adjoint w hw]

variable [Fintype V]

omit [Fintype E] in
/-- Among directions giving the very same repair, project off the kernel
in a separately chosen slot metric. -/
theorem least_direction (m : V → ℝ) (hm : ∀ i, 0 < m i) (hd : d ∈ J.range) :
    ∃ x, J x = d ∧ ∀ y, J y = d →
      pairing m y y = pairing m x x + pairing m (y-x) (y-x) := by
  obtain ⟨u,rfl⟩ := hd
  let a := weightedCoordinates m hm
  let K := J.ker.map a.toLinearMap
  obtain ⟨_,⟨v,hv,rfl⟩,h⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) (a u)
  have e : J (u-v) = J u := by rw [map_sub,LinearMap.mem_ker.mp hv,sub_zero]
  refine ⟨u-v,e,?_⟩
  intro y hy
  have sub : y-(u-v) ∈ J.ker := by rw [LinearMap.mem_ker,map_sub,hy,e,sub_self]
  have orth : pairing m (y-(u-v)) (u-v) = 0 := by
    rw [← weightedCoordinates_inner m hm,map_sub _ u]
    exact (K.mem_orthogonal _).mp h _ ⟨_,sub,rfl⟩
  have eq := pairing_pythagoras m (y-(u-v)) (u-v) orth
  rwa [sub_add_cancel,add_comm (pairing _ _ _)] at eq

end
end Incidence.SemanticEnergy
