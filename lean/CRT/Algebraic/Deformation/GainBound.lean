module

public import CRT.Algebraic.Deformation.RepairGain
import Mathlib.Tactic.Linarith

/-! # Sharp correlation bounds and conditioning of least-energy lifts -/

@[expose] public section

namespace Incidence.SemanticEnergy
open AffineGraph
noncomputable section

variable {V W E F : Type} [Fintype E] {J : (V → ℝ) →ₗ[ℝ] (E → ℝ)}
  {L : (W → ℝ) →ₗ[ℝ] (E → ℝ)} {w r d : E → ℝ} (hw : ∀ e, 0 < w e)

include hw in
/-- The best squared cosine bound against the new directions is exactly
the relative improvement. This formulation includes zero residuals. -/
theorem Gain.angle (g : Gain J L w r d) (c : ℝ) (hc : 0 ≤ c) :
    pairing w d d ≤ c * pairing w r r ↔
    ∀ v ∈ J.range, (∀ x, pairing w (L x) v = 0) →
      pairing w v r ^ 2 ≤ pairing w v v * (c * pairing w r r) := by
  constructor
  · rintro h _ ⟨u,rfl⟩ _
    exact (g.test hw u).trans
      (mul_le_mul_of_nonneg_left h (pairing_nonneg _ _ (fun e => (hw e).le)))
  intro h
  have k := h d g.attainable g.perpendicular
  obtain ⟨u,rfl⟩ := g.attainable
  have e := g.projected u
  rw [pairing_sub_right,sub_eq_zero] at e
  rw [e,pow_two] at k
  by_cases hd : J u = 0
  · rw [hd]
    have hz := mul_nonneg hc (pairing_nonneg w r (fun i => (hw i).le))
    simpa [pairing] using hz
  have nz : 0 < pairing w (J u) (J u) := lt_of_le_of_ne
    (pairing_nonneg _ _ fun i => (hw i).le) (Ne.symm (mt (pairing_self_zero _ _ hw).mp hd))
  exact le_of_mul_le_mul_left k nz

variable [Fintype V]

include hw in
/-- A lower singular-value bound is only needed on the orthogonal
complement of the kernel. The resulting direction is also minimum energy. -/
theorem Gain.conditioned (g : Gain J L w r d) (m : V → ℝ) (hm : ∀ v, 0 < m v)
    (σ : ℝ) (pos : 0 < σ)
    (gap : ∀ x, (∀ v ∈ J.ker, pairing m v x = 0) →
      σ^2 * pairing m x x ≤ pairing w (J x) (J x)) :
    ∃ x, J x = d ∧ pairing m x x ≤ pairing w r r / σ^2 ∧
      ∀ y, J y = d → pairing m x x ≤ pairing m y y := by
  obtain ⟨x,hx,h⟩ := least_direction m hm g.attainable
  have orth (v) (hv : v ∈ J.ker) : pairing m v x = 0 := by
    have e := h (v+x) (by rw [map_add,LinearMap.mem_ker.mp hv,zero_add,hx])
    rw [add_sub_cancel_right,pairing_add_right,pairing_symm _ _ v,
      pairing_symm _ (v+x) x,pairing_add_right,pairing_add_right,
      pairing_symm _ x v] at e
    linarith
  refine ⟨x,hx,?_,?_⟩
  · rw [le_div_iff₀ (pow_pos pos _),mul_comm]
    have e := gap x orth
    rw [hx] at e
    exact e.trans (by rw [g.identity]; exact le_add_of_nonneg_left (pairing_nonneg _ _ (fun i => (hw i).le)))
  intro y hy
  rw [h y hy]
  exact le_add_of_nonneg_right (pairing_nonneg _ _ fun i => (hm i).le)

open AffineGraph.Graph
variable {A B : Type} [Fintype F] [DecidableEq F]
  {G : Graph E A} {H : Graph F B} (q : G.Map H)
  (K : (W → ℝ) →ₗ[ℝ] (F → ℝ))

include hw in
omit [Fintype V] in
theorem uniform_zero (onto : Function.Surjective q.vertex)
    (comm : ∀ x, L x = K x ∘ q.vertex) (nested : L.range ≤ J.range) :
    (∀ u, q.average w (J u) ∈ K.range) ↔
    ∀ y, (∀ x, pairing (pushMass q.vertex w) (K x) y = 0) →
      ∀ z, Gain J L w (y ∘ q.vertex) z → pairing w z z = 0 := by
  rw [average_range_iff q J K w hw onto]
  constructor
  · exact fun h y hy _ g => (g.zero_iff hw).mpr (h y hy)
  intro h y hy
  have orth (x) : pairing w (L x) (y ∘ q.vertex) = 0 := by
    rw [comm,← pushMass_pairing,hy]
  obtain ⟨z,g,_⟩ := gain_exists J L w hw nested _ orth
  exact (g.zero_iff hw).mp (h y hy z g)

end
end Incidence.SemanticEnergy
