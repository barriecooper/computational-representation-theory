module

public import CRT.Algebraic.Affine.FoldCompression
public import CRT.Algebraic.Affine.WeightedEuclidean
public import CRT.Algebraic.Deformation.PortJet

/-! # Weighted normals of semantic rows and least-squares repair -/

@[expose] public section

namespace Incidence.SemanticEnergy
open AffineGraph AffineGraph.Graph
open scoped RealInnerProductSpace
noncomputable section

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
  (J : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (m : V → ℝ) (hm : ∀ v, 0 < m v)
  (w : E → ℝ) (hw : ∀ e, 0 < w e)

def adj : (E → ℝ) →ₗ[ℝ] (V → ℝ) :=
  let a := weightedCoordinates m hm
  let b := weightedCoordinates w hw
  a.symm.toLinearMap.comp ((LinearMap.adjoint
    (b.toLinearMap.comp (J.comp a.symm.toLinearMap))).comp b.toLinearMap)

def normal := (adj J m hm w hw).comp J

theorem dual (x : V → ℝ) (y : E → ℝ) :
    pairing m x (adj J m hm w hw y) = pairing w (J x) y := by
  rw [← weightedCoordinates_inner m hm,← weightedCoordinates_inner w hw]
  simp [adj,LinearMap.adjoint_inner_right]

theorem kernel (x : V → ℝ) : normal J m hm w hw x = 0 ↔ J x = 0 := by
  change adj J m hm w hw (J x) = 0 ↔ _
  constructor
  · intro h
    rw [← pairing_self_zero _ _ hw,← dual J m hm w hw,h]
    simp [pairing]
  intro h
  rw [h,map_zero]

include hw in
omit [Fintype V] in
/-- Orthogonal projection onto the weighted image always has a preimage.
No injectivity or surjectivity of the Jacobian is assumed. -/
theorem repair (r : E → ℝ) :
    ∃ x, ∀ y, pairing w (J y) (r - J x) = 0 := by
  let b := weightedCoordinates w hw
  let K := LinearMap.range (b.toLinearMap.comp J)
  obtain ⟨_,⟨x,rfl⟩,h⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) (b r)
  refine ⟨x,fun y => ?_⟩
  rw [← weightedCoordinates_inner w hw,map_sub]
  exact (K.mem_orthogonal _).mp h _ ⟨y,rfl⟩

omit [Fintype V] in
theorem cost (r : E → ℝ) (x : V → ℝ) (h : ∀ y, pairing w (J y) (r - J x) = 0)
    (u : V → ℝ) :
    pairing w (r - J u) (r - J u) =
      pairing w (r - J x) (r - J x) + pairing w (J (x-u)) (J (x-u)) := by
  rw [← pairing_pythagoras _ _ _ ((pairing_symm _ _ _).trans (h (x-u))),
    map_sub,sub_add_sub_cancel]

include hw in
omit [Fintype V] in
theorem minimum (r : E → ℝ) (x : V → ℝ) (h : ∀ y, pairing w (J y) (r - J x) = 0)
    (u : V → ℝ) :
    pairing w (r - J x) (r - J x) ≤ pairing w (r - J u) (r - J u) ∧
    (pairing w (r - J x) (r - J x) = pairing w (r - J u) (r - J u) ↔ J x = J u) := by
  rw [cost J w r x h u,le_add_iff_nonneg_right,eq_comm,add_eq_left,
    pairing_self_zero _ _ hw,map_sub,sub_eq_zero]
  exact ⟨pairing_nonneg _ _ (fun e => (hw e).le),Iff.rfl⟩

variable {A B : Type} {G : Graph V A} {H : Graph W B} (f : G.Map H)
  [DecidableEq W] [DecidableEq F] (q : E → F)
  (L : (W → ℝ) →ₗ[ℝ] (F → ℝ))
  (comm : ∀ x, J (x ∘ f.vertex) = L x ∘ q)

include comm in
omit [DecidableEq W] [Fintype W] [Fintype V] in
theorem aggregate (x y : W → ℝ) :
    pairing (pushMass q w) (L x) (L y) =
      pairing w (J (x ∘ f.vertex)) (J (y ∘ f.vertex)) := by
  rw [pushMass_pairing,comm,comm]

variable (onto : Function.Surjective f.vertex) (rows : Function.Surjective q)

include comm in
theorem compression (y : W → ℝ) :
    normal L _ (pushMass_positive _ onto m hm) _ (pushMass_positive _ rows w hw) y =
      f.average m (normal J m hm w hw (y ∘ f.vertex)) := by
  let M := pushMass f.vertex m
  let a := normal L _ (pushMass_positive _ onto m hm) _ (pushMass_positive _ rows w hw) y
  let b := f.average m (normal J m hm w hw (y ∘ f.vertex))
  have eq (x : W → ℝ) : pairing M x a = pairing M x b := by
    unfold M a b normal
    rw [LinearMap.comp_apply,dual,aggregate J w f q L comm,f.adjoint m hm,
      LinearMap.comp_apply,dual]
  apply sub_eq_zero.mp
  rw [← pairing_self_zero _ _ (pushMass_positive _ onto m hm),pairing_sub_right]
  exact sub_eq_zero.mpr (eq (a-b))

include comm in
theorem intertwines (y : W → ℝ) :
    normal J m hm w hw (y ∘ f.vertex) =
      normal L _ (pushMass_positive _ onto m hm) _ (pushMass_positive _ rows w hw) y ∘ f.vertex ↔
    ∃ z, normal J m hm w hw (y ∘ f.vertex) = z ∘ f.vertex := by
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨z,h⟩
  rw [compression J m hm w hw f q L comm onto rows,h]
  exact funext fun v => (f.average_pull m hm z v).symm

end
end Incidence.SemanticEnergy

namespace Incidence.PortJet
open AffineGraph AffineGraph.Graph
variable {V W L : Type} [Fintype V] [Fintype W] [DecidableEq W]
  {P : RootedPorts V} {Q : RootedPorts W} {D : P.Decorated L} {E : Q.Decorated L}

theorem compress_internal (p : Rules L ℝ) (f : D.Map E) (onto : Function.Surjective f.vertex)
    (z : W → Bank ℝ) (m w : V → ℝ) (hm : ∀ v, 0 < m v) (hw : ∀ v, 0 < w v)
    (y : W → ℝ) :
    SemanticEnergy.normal (internalMap E p z) _ (pushMass_positive _ onto m hm)
      _ (pushMass_positive _ onto w hw) y =
    f.toSubstitution.graphMap.average m (SemanticEnergy.normal
      (internalMap D p (z ∘ f.vertex)) m hm w hw (y ∘ f.vertex)) :=
  SemanticEnergy.compression _ m hm w hw f.toSubstitution.graphMap f.vertex _
    (internal_pull p f z) onto onto y

end Incidence.PortJet
