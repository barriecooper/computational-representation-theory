module

public import CRT.Algebraic.Geometry.Results.BudgetedLaurent
public import CRT.Representations.Sections.Approximation
public import Mathlib.Analysis.SpecificLimits.Basic
meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.ChartObstruction

open Linearized TwoChart Set

noncomputable section

/-- The coefficientwise bound on the finitely supported overlap row is
independent of the choice of a containing coefficient box. -/
def RowBound (r : LaurentRow) (ε : ℝ) : Prop := ∀ e, ‖r e‖ ≤ ε

theorem insertGap_outside (w : ℕ) (g : GapVector w) {e : ℤ}
    (he : e ∉ range (gapExponent w)) : insertGap w g e = 0 := by
  change Finsupp.mapDomain (gapExponent w)
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm g) e = 0
  exact Finsupp.mapDomain_of_notMem_range _ _ he

theorem projected_row_bound {w : ℕ} (P : GapVector w →ₗ[ℂ] GapVector w)
    {r : LaurentRow} {ε : ℝ} (hr : RowBound r ε)
    (hP : ∀ i, ‖P (gap w r) i‖ ≤ ε) :
    RowBound (projectOverlapRow w P r) ε := by
  intro e
  by_cases he : e ∈ range (gapExponent w)
  · obtain ⟨i, rfl⟩ := he
    have eq := congrFun (projectOverlapRow_gap w P r) i
    rw [gap_apply] at eq
    rw [eq]
    exact hP i
  · change ‖(r - insertGap w (gap w r) + insertGap w (P (gap w r))) e‖ ≤ ε
    simpa only [Finsupp.add_apply, Finsupp.sub_apply, insertGap_outside _ _ he,
      sub_zero, add_zero] using hr e

theorem retainFirstGap_bound (g : GapVector 3) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖g i‖ ≤ ε) : ∀ i, ‖retainFirstGap g i‖ ≤ ε := by
  intro i
  fin_cases i
  · simpa [retainFirstGap] using h 0
  · simpa [retainFirstGap] using hε

theorem retainFirstGap_idempotent (g : GapVector 3) :
    retainFirstGap (retainFirstGap g) = retainFirstGap g := by
  ext i
  fin_cases i <;> simp [retainFirstGap]

theorem weight_three_row_projection (r : LaurentRow) :
    projectOverlapRow 3 retainFirstGap (projectOverlapRow 3 retainFirstGap r) =
      projectOverlapRow 3 retainFirstGap r := by
  have he := projectOverlapRow_gap 3 retainFirstGap r
  change projectOverlapRow 3 retainFirstGap r -
      insertGap 3 (gap 3 (projectOverlapRow 3 retainFirstGap r)) +
      insertGap 3 (retainFirstGap (gap 3 (projectOverlapRow 3 retainFirstGap r))) = _
  rw [he, retainFirstGap_idempotent, sub_add_cancel]

theorem weight_three_row_error (r s : LaurentRow) {ε : ℝ} (hε : 0 ≤ ε)
    (h : RowBound (r - s) ε) :
    RowBound (projectOverlapRow 3 retainFirstGap r - projectOverlapRow 3 retainFirstGap s) ε := by
  rw [← map_sub]
  apply projected_row_bound _ h (retainFirstGap_bound _ hε _)
  intro i
  rw [gap_apply]
  exact h _

/-- A bound of one on the full row and the two-dimensional obstruction
coordinates. The projection still commutes with the actual chart squares
and fixes actual correction differences. -/
theorem weight_three_stability (r : LaurentRow) (g : GapVector 3) (p : Polynomial ℂ × Polynomial ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hr : RowBound r ε) (hg : ∀ i, ‖g i‖ ≤ ε) :
    RowBound (projectOverlapRow 3 retainFirstGap r) ε ∧
      (∀ i, ‖weightedObstructionEquiv (w := 3) (by decide) ((weightedLaurent 3).connecting
        ((weightedLaurent 3).localTargets.rangeRestrict
          (projectLocalPairs 3 retainFirstGap (markedRows 3 g p)))) i‖ ≤ ε) ∧
      projectOverlapRow 3 retainFirstGap (rowDifference 3 p) = rowDifference 3 p := by
  refine ⟨projected_row_bound retainFirstGap hr (retainFirstGap_bound _ hε ?_), ?_, ?_⟩
  · intro i
    rw [gap_apply]
    exact hr _
  · rw [projected_connecting]
    exact retainFirstGap_bound g hε hg
  · exact projectOverlapRow_fixed retainFirstGap (gap_rowDifference (by decide) p)

end

end Incidence.ChartObstruction

namespace Incidence.StableRepresentation

/-- A comparison with an explicit defect in the readout square. -/
theorem error_transport {A B E : Type*} [PseudoMetricSpace B] [PseudoMetricSpace E]
    (map : B → E) (L : NNReal) (hL : LipschitzWith L map)
    (g f : A → B) (target : A → E) (x : A) {ε δ : ℝ}
    (err : dist (g x) (f x) ≤ ε) (defect : dist (map (f x)) (target x) ≤ δ) :
    dist (map (g x)) (target x) ≤ (L : ℝ) * ε + δ :=
  (dist_triangle _ (map (f x)) _).trans (add_le_add
    ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left err L.property)) defect)

theorem reconstruction_error {B E : Type*} [PseudoMetricSpace B] [PseudoMetricSpace E]
    (map : B → E) (back : E → B) (M : NNReal) (hM : LipschitzWith M back)
    (hback : Function.LeftInverse back map) (x y : B) :
    dist x y ≤ (M : ℝ) * dist (map x) (map y) := by
  have h := hM.dist_le_mul (map x) (map y)
  rwa [hback x, hback y] at h

/-- Scalar framed equation with the scaled state as its readout. -/
noncomputable def scalarFrame (a : ℝ) : ℝ →ₗ[ℝ] ℝ := a • LinearMap.id

theorem scalarFrame_apply (a x : ℝ) : scalarFrame a x = a * x := rfl

theorem scalarFrame_residual (a x y : ℝ) :
    ‖scalarFrame a x - scalarFrame a y‖ = ‖a‖ * ‖x - y‖ := by
  rw [scalarFrame_apply, scalarFrame_apply, ← mul_sub, norm_mul]

theorem scalarFrame_error (a x y : ℝ) (ha : a ≠ 0) :
    ‖x - y‖ = ‖a‖⁻¹ * ‖scalarFrame a x - scalarFrame a y‖ := by
  rw [scalarFrame_residual, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]

noncomputable def parameter (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem singular_frame (n : ℕ) :
    scalarFrame (parameter n) ((n : ℝ) + 1) = 1 ∧
      ‖parameter n‖⁻¹ = (n : ℝ) + 1 ∧ scalarFrame 1 1 = 1 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  simp [parameter, scalarFrame_apply, hn.ne', Real.norm_eq_abs, abs_of_nonneg hn.le]

theorem parameter_tends_to_zero : Filter.Tendsto parameter Filter.atTop (nhds 0) := by
  unfold parameter
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem sensitivity_unbounded (bound : ℝ) : ∃ n, bound < ‖parameter n‖⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  exact ⟨n, (singular_frame n).2.1 ▸ (by linarith : bound < (n : ℝ) + 1)⟩

theorem zero_frame_misses_one : ¬ ∃ x, scalarFrame 0 x = 1 := by
  simp [scalarFrame_apply]

end Incidence.StableRepresentation
