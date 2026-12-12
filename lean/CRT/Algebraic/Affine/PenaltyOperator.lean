module

public import CRT.Algebraic.Affine.GraphDeformation

@[expose] public section

namespace Incidence.AffineGraph.Graph

open scoped BigOperators
open Filter

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

/-- The mass-dual normal to the equal-value constraint of one actual edge. -/
def edgeNormal (m : V → ℝ) (i : E) : V → ℝ :=
  G.incidenceAdjoint m (Pi.single i 1) (fun _ => 1)

theorem edgeNormal_pair (m : V → ℝ) (hm : ∀ v, m v ≠ 0) (i : E) (x : V → ℝ) :
    pairing m x (G.edgeNormal m i) = G.deltaOver x i := by
  rw [edgeNormal, G.adjoint_pairing m _ hm]
  unfold pairing
  simp [Pi.single_apply, ite_mul]

theorem laplacian_update (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (w : E → ℝ) (i : E) (t : ℝ) (x : V → ℝ) :
    G.laplacian m (Function.update w i t) x =
      G.laplacian m (Function.update w i 0) x + (t*G.deltaOver x i) • G.edgeNormal m i := by
  let d := G.laplacian m (Function.update w i t) x -
    (G.laplacian m (Function.update w i 0) x + (t*G.deltaOver x i) • G.edgeNormal m i)
  apply sub_eq_zero.mp
  apply (pairing_self_zero m d hm).mp
  change pairing m d (_ - _) = 0
  have hs (r : ℝ) (a b : V → ℝ) : pairing m a (r • b) = r * pairing m a b := by
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change _ * _ * (r*b v) = _
    ring
  simp only [pairing_sub_right, pairing_add_right, hs, Graph.laplacian,
    G.adjoint_pairing m _ (fun v => (hm v).ne'), G.edgeNormal_pair m (fun v => (hm v).ne')]
  unfold pairing
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i,
      Function.update w i t j * G.deltaOver d j * G.deltaOver x j) =
      ∑ j ∈ Finset.univ.erase i, Function.update w i 0 j * G.deltaOver d j * G.deltaOver x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  ring

theorem laplacian_deletion_limit (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (w : E → ℝ) (i : E) (x : V → ℝ) :
    Tendsto (fun t : ℝ => G.laplacian m (Function.update w i t) x) (nhds 0)
      (nhds (G.laplacian m (Function.update w i 0) x)) := by
  have he := fun t => G.laplacian_update m hm w i t x
  rw [funext he]
  apply tendsto_pi_nhds.mpr
  intro v
  change Tendsto (fun t : ℝ => G.laplacian m (Function.update w i 0) x v +
    t * G.deltaOver x i * G.edgeNormal m i v) _ _
  exact (continuous_const.add ((continuous_id.mul continuous_const).mul
    continuous_const)).tendsto' _ _ (by simp)

omit [Fintype V] in
theorem edgeNormal_value (m : V → ℝ) (i : E) (v : V) :
    G.edgeNormal m i v =
      ((if G.target i = v then 1 else 0) - (if G.source i = v then 1 else 0)) / m v := by
  unfold edgeNormal incidenceAdjoint
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [Pi.single_eq_same, mul_one]
  apply add_eq_right.mpr
  apply Finset.sum_eq_zero
  intro e he
  rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase he)]
  simp

omit [Fintype V] in
theorem edgeNormal_discrepancy (m : V → ℝ) (i : E) (h : G.source i ≠ G.target i) :
    G.deltaOver (G.edgeNormal m i) i = (m (G.target i))⁻¹ + (m (G.source i))⁻¹ := by
  change G.edgeNormal m i (G.target i) - G.edgeNormal m i (G.source i) = _
  simp [G.edgeNormal_value, h, Ne.symm h, neg_div, one_div]

/-- Orthogonal correction to the equal-endpoint subspace. -/
def equalEndpointProjection (m : V → ℝ) (i : E) (x : V → ℝ) : V → ℝ :=
  x - (G.deltaOver x i / G.deltaOver (G.edgeNormal m i) i) • G.edgeNormal m i

omit [Fintype V] in
theorem equalEndpoint_projection (m : V → ℝ) (hm : ∀ v, 0 < m v) (i : E)
    (h : G.source i ≠ G.target i) (x : V → ℝ) :
    G.deltaOver (G.equalEndpointProjection m i x) i = 0 := by
  have hd : 0 < G.deltaOver (G.edgeNormal m i) i := by
    rw [G.edgeNormal_discrepancy m i h]
    exact add_pos (inv_pos.mpr (hm _)) (inv_pos.mpr (hm _))
  rw [equalEndpointProjection, map_sub, map_smul]
  change G.deltaOver x i - (G.deltaOver x i / G.deltaOver (G.edgeNormal m i) i) *
    G.deltaOver (G.edgeNormal m i) i = 0
  rw [div_mul_cancel₀ _ hd.ne', sub_self]

theorem equalEndpoint_orthogonal (m : V → ℝ) (hm : ∀ v, 0 < m v) (i : E)
    (x y : V → ℝ) (h : G.deltaOver y i = 0) :
    pairing m y (x - G.equalEndpointProjection m i x) = 0 := by
  have hs (r : ℝ) (b : V → ℝ) : pairing m y (r • b) = r * pairing m y b := by
    unfold pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change _ * _ * (r*b v) = _
    ring
  rw [equalEndpointProjection, sub_sub_cancel, hs,
    G.edgeNormal_pair m (fun v => (hm v).ne'), h, mul_zero]

/-- Remove the target vertex and identify its value with the source vertex. -/
def mergeEndpoints (i : E) (hi : G.source i ≠ G.target i) (v : V) :
    {u : V // u ≠ G.target i} :=
  if h : v = G.target i then ⟨G.source i,hi⟩ else ⟨v,h⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem mergeEndpoints_surjective (i : E) (hi : G.source i ≠ G.target i) :
    Function.Surjective (G.mergeEndpoints i hi) := by
  intro v
  exact ⟨v.val, by simp [mergeEndpoints, v.property]⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem mergeEndpoints_edge (i : E) (hi : G.source i ≠ G.target i) :
    G.mergeEndpoints i hi (G.source i) = G.mergeEndpoints i hi (G.target i) := by
  simp [mergeEndpoints, hi]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem equalEndpoint_iff_pullback (i : E) (hi : G.source i ≠ G.target i) (x : V → ℝ) :
    G.deltaOver x i = 0 ↔ ∃ y : {u : V // u ≠ G.target i} → ℝ,
      x = y ∘ G.mergeEndpoints i hi := by
  constructor
  · intro he
    refine ⟨fun v => x v.val, ?_⟩
    funext v
    change x (G.target i)-x (G.source i) = 0 at he
    by_cases h : v = G.target i
    · simpa [Function.comp_def, mergeEndpoints, h] using sub_eq_zero.mp he
    · simp [mergeEndpoints, h]
  · rintro ⟨y,rfl⟩
    exact G.contracted_edge_loop _ i (G.mergeEndpoints_edge i hi) y


end

end Incidence.AffineGraph.Graph
