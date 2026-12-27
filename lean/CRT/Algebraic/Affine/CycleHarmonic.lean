module

public import CRT.Algebraic.Affine.CycleMatching

public import CRT.Algebraic.Affine.GraphEnergy
public import CRT.Algebraic.Affine.BalancedSubdivision

/-!
# Two prices for the same repair

For positive lengths the harmonic residual spreads the defect in proportion to length. A unit
defect on lengths 1, 1, 2 leaves residuals 1/4, 1/4, 1/2. Both prices are 1/4 in this
example. Double the defect to see the difference between the uniform rate and quadratic
energy.
-/

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- Pair integrated edge values with reciprocal length weights. A longer edge can carry a larger
residual at the same cost per unit length. -/
def edgePair (l e f : Edges n ℝ) : ℝ := pairing (fun i => (l i)⁻¹) e f

/-- Sum squared edge residuals divided by their lengths. Positivity of lengths is imposed in the
minimizing theorems. This energy is independent of the operations used to find a potential. -/
def edgeEnergy (l e : Edges n ℝ) : ℝ := edgePair l e e

/-- Multiply each length by the signed mean rise per unit length. Reversing the sign of the total
reverses every component. -/
def harmonic (l : Edges n ℝ) (s : ℝ) : Edges n ℝ :=
  fun i => (s / total n l) * l i

theorem total_sum {R : Type} [CommRing R] (e : Edges n R) : total n e = ∑ i, e i := by
  simp [total, Fintype.sum_sum_type]

theorem total_harmonic (l : Edges n ℝ) (hl : ∀ i, 0 < l i) (s : ℝ) :
    total n (harmonic l s) = s := by
  change total n ((s / total n l) • l) = s
  rw [map_smul]
  exact div_mul_cancel₀ _ (total_length_pos l hl).ne'

/-- Pairing against the harmonic vector sees only the total. In particular a change by a gradient
contributes zero to the cross term. -/
theorem edgePair_harmonic (l : Edges n ℝ) (hl : ∀ i, 0 < l i) (s : ℝ) (e : Edges n ℝ) :
    edgePair l (harmonic l s) e = (s / total n l) * total n e := by
  rw [total_sum e, Finset.mul_sum]
  unfold edgePair pairing harmonic
  apply Finset.sum_congr rfl
  intro i _
  have h := (hl i).ne'
  field_simp

/-- Doubling the cycle defect quadruples energy. For total `s` and total length `L` the value is
`s² / L`. Strict positivity permits the length cancellations. At length four in total,
defects one and two cost 1/4 and 1. -/
theorem harmonic_energy (l : Edges n ℝ) (hl : ∀ i, 0 < l i) (s : ℝ) :
    edgeEnergy l (harmonic l s) = s^2 / total n l := by
  rw [edgeEnergy, edgePair_harmonic l hl, total_harmonic l hl]
  ring

theorem harmonic_adjoint_zero (l : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ v, 0 < mass v) (s : ℝ) :
    (graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) (harmonic l s) = 0 := by
  let a := (graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) (harmonic l s)
  apply (pairing_self_zero mass a hm).mp
  rw [(graph n).adjoint_pairing mass (fun i => (l i)⁻¹) (fun i => (hm i).ne')]
  change edgePair l ((graph n).deltaOver a) (harmonic l s) = 0
  rw [edgePair, pairing_symm, ← edgePair, edgePair_harmonic l hl, total_delta, mul_zero]

/-- Orthogonal decomposition in a fixed class. The residual part has zero
total, so the existing path integral lifts it to an actual potential. -/
theorem energy_decomposition (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    edgeEnergy l e = (total n e)^2 / total n l +
      edgeEnergy l (e - harmonic l (total n e)) := by
  let h := harmonic l (total n e)
  have ht : total n (e-h) = 0 := by rw [map_sub, total_harmonic l hl, sub_self]
  have ho : edgePair l h (e-h) = 0 := by
    change edgePair l (harmonic l (total n e)) (e-h) = 0
    rw [edgePair_harmonic l hl, ht, mul_zero]
  have he : h + (e-h) = e := by abel
  have hp := pairing_pythagoras (fun i => (l i)⁻¹) h (e-h) ho
  rw [he] at hp
  exact hp.trans (congrArg (fun x => x + edgeEnergy l (e-h)) (harmonic_energy l hl _))

/-- Among edge lists of a fixed total, only the proportional allocation attains the energy bound.
Uniqueness concerns the residual vector. Adding a constant to all heights remains invisible. -/
theorem unique_energy_minimum (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    (total n e)^2 / total n l ≤ edgeEnergy l e ∧
    (edgeEnergy l e = (total n e)^2 / total n l ↔ e = harmonic l (total n e)) := by
  have h := energy_decomposition l e hl
  have hn := pairing_nonneg (fun i => (l i)⁻¹) (e - harmonic l (total n e))
    (fun i => inv_nonneg.mpr (hl i).le)
  refine ⟨by unfold edgeEnergy edgePair at h ⊢; linarith, ?_⟩
  have hz := pairing_self_zero (fun i => (l i)⁻¹) (e - harmonic l (total n e))
    (fun i => inv_pos.mpr (hl i))
  change edgeEnergy l (e - harmonic l (total n e)) = 0 ↔ _ at hz
  constructor
  · intro he
    apply sub_eq_zero.mp
    exact hz.mp (by linarith)
  · intro he
    have hc := hz.mpr (sub_eq_zero.mpr he)
    rw [h, hc, add_zero]

/-- The minimizing residual can actually be reached from the given marks by subtracting a
gradient. The same heights witness the weighted uniform bound. -/
theorem harmonic_attained (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    ∃ u : Vertices n ℝ, e - (graph n).deltaOver u = harmonic l (total n e) ∧
      Weighted l (e - (graph n).deltaOver u) ‖weightedMean l e‖ := by
  obtain ⟨u, hu⟩ := weighted_potential l e hl
  refine ⟨u, hu, fun i => ?_⟩
  rw [hu]
  change ‖weightedMean l e * l i‖ ≤ l i * ‖weightedMean l e‖
  rw [norm_mul, Real.norm_of_nonneg (hl i).le, mul_comm]

/-- Face adjoint for a real scalar face with unit mass. -/
def faceAdjoint (l : Edges n ℝ) (filled : Bool) (s : ℝ) : Edges n ℝ :=
  if filled then fun i => l i * s else 0

theorem faceAdjoint_pair (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) (filled : Bool) (s : ℝ) :
    edgePair l e (faceAdjoint l filled s) =
      (overlap (R := ℝ) n filled).d₁ e * s := by
  cases filled
  · simp [edgePair, pairing, faceAdjoint, overlap]
  · change edgePair l e (fun i => l i * s) = total n e * s
    rw [total_sum, Finset.sum_mul]
    unfold edgePair pairing
    apply Finset.sum_congr rfl
    intro i _
    have h := (hl i).ne'
    field_simp

/-- Actual two-arrow degree-one Laplacian of the cycle complex. -/
def edgeLaplacian (l : Edges n ℝ) (mass : Vertices n ℝ) (filled : Bool) (e : Edges n ℝ) :
    Edges n ℝ :=
  (graph n).deltaOver ((graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) e) +
    faceAdjoint l filled ((overlap (R := ℝ) n filled).d₁ e)

theorem edgeLaplacian_kernel (l e : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ i, 0 < mass i) (filled : Bool) :
    edgeLaplacian l mass filled e = 0 ↔
      (graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) e = 0 ∧
      (overlap (R := ℝ) n filled).d₁ e = 0 := by
  let a := (graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) e
  let d := (overlap (R := ℝ) n filled).d₁ e
  have hpair : edgePair l e (edgeLaplacian l mass filled e) = pairing mass a a + d*d := by
    change edgePair l e ((graph n).deltaOver a + faceAdjoint l filled d) = _
    unfold edgePair
    rw [pairing_add_right, show pairing (fun i => (l i)⁻¹) e (faceAdjoint l filled d) = d*d
      from faceAdjoint_pair l e hl filled d, pairing_symm _ e, ← (graph n).adjoint_pairing mass _ (fun i => (hm i).ne')]
  constructor
  · intro hz
    rw [hz] at hpair
    have hs : pairing mass a a + d*d = 0 := by
      simpa [edgePair, pairing] using hpair.symm
    have hn := pairing_nonneg mass a (fun i => (hm i).le)
    have ha := (pairing_self_zero mass a hm).mp (by nlinarith [mul_self_nonneg d])
    exact ⟨ha, by nlinarith⟩
  · rintro ⟨ha,hd⟩
    unfold edgeLaplacian
    rw [ha, hd, map_zero, zero_add]
    funext i
    cases filled <;> simp [faceAdjoint]

theorem harmonic_unique_in_class (l e : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ i, 0 < mass i)
    (h : (graph n).incidenceAdjoint mass (fun i => (l i)⁻¹) e = 0) :
    e = harmonic l (total n e) := by
  obtain ⟨u,hu,_⟩ := harmonic_attained l e hl
  let r := e - harmonic l (total n e)
  have hr : (graph n).deltaOver u = r := by
    change _ = e - harmonic l (total n e)
    rw [← hu]
    abel
  have he : edgePair l r e = 0 := by
    rw [← hr, edgePair, ← (graph n).adjoint_pairing mass _ (fun i => (hm i).ne'), h]
    simp [pairing]
  have hp : edgePair l r (harmonic l (total n e)) = 0 := by
    rw [edgePair, pairing_symm, ← edgePair, edgePair_harmonic l hl, show total n r = 0 by
      rw [← hr, total_delta], mul_zero]
  have hz : edgePair l r r = 0 := by
    change pairing _ r (e - harmonic l (total n e)) = 0
    rw [pairing_sub_right, ← edgePair, ← edgePair, he, hp, sub_self]
  exact sub_eq_zero.mp ((pairing_self_zero _ r (fun i => inv_pos.mpr (hl i))).mp hz)

theorem cycle_harmonic_kernel (l e : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ i, 0 < mass i) :
    edgeLaplacian l mass false e = 0 ↔ e = harmonic l (total n e) := by
  rw [edgeLaplacian_kernel l e hl mass hm]
  exact ⟨fun h => harmonic_unique_in_class l e hl mass hm h.1, fun h =>
    ⟨h ▸ harmonic_adjoint_zero l hl mass hm (total n e), rfl⟩⟩

/-- The actual unfilled graph cohomology class has a unique harmonic
representative, with inverse given by the same cycle total. -/
def harmonicClassEquiv (l : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ i, 0 < mass i) :
    ((graph n).incidence (R := ℝ)).H1 ≃
      {e : Edges n ℝ // edgeLaplacian l mass false e = 0} where
  toFun z := ⟨harmonic l (classTotal n z), (cycle_harmonic_kernel _ _ hl mass hm).mpr
    (by rw [total_harmonic l hl])⟩
  invFun e := (classTotal n).symm (total n e.val)
  left_inv z := by simp [total_harmonic l hl]
  right_inv e := by
    apply Subtype.ext
    change harmonic l (classTotal n ((classTotal n).symm (total n e.val))) = e.val
    rw [LinearEquiv.apply_symm_apply]
    exact ((cycle_harmonic_kernel l e.val hl mass hm).mp e.property).symm

/-- The harmonic representative attains the uniform optimum too. Coincidence of the optimizer
does not identify the linear and quadratic price functions. -/
theorem weighted_inf_attained_by_harmonic (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    Weighted l (harmonic l (total n e)) (repairInf l e) := by
  obtain ⟨u, hu, hw⟩ := harmonic_attained l e hl
  rw [hu] at hw
  simpa [repairInf_eq l e hl, weightedMean, norm_div,
    Real.norm_of_nonneg (total_length_pos l hl).le] using hw

/-- The descended connecting class selects the same harmonic representative. -/
theorem connecting_harmonic (l r : Edges n ℝ) (u : Vertices n ℝ) :
    harmonic l (classTotal n ((graph n).classEquiv ((graph n).restricted.connecting
      ((graph n).restricted.localTargets.rangeRestrict ((graph n).lift (u,r)))))) =
      harmonic l (total n r) := by
  rw [graph_connecting_total]

theorem filled_harmonic (l e : Edges n ℝ)
    (closed : (overlap (R := ℝ) n true).d₁ e = 0) :
    harmonic l (total n e) = 0 := by
  have h : total n e = 0 := closed
  funext i
  simp [harmonic, h]

theorem filled_laplacian_kernel (l e : Edges n ℝ) (hl : ∀ i, 0 < l i)
    (mass : Vertices n ℝ) (hm : ∀ i, 0 < mass i) :
    edgeLaplacian l mass true e = 0 ↔ e = 0 := by
  rw [edgeLaplacian_kernel l e hl mass hm]
  constructor
  · intro ⟨ha,hd⟩
    exact (harmonic_unique_in_class l e hl mass hm ha).trans (filled_harmonic l e hd)
  · rintro rfl
    refine ⟨?_, map_zero _⟩
    funext v
    simp [Graph.incidenceAdjoint]

end

end Incidence.AffineGraph.Cycle
