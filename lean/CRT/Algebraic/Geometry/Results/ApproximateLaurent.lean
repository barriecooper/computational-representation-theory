module

public import CRT.Algebraic.Geometry.Results.StableLaurent

@[expose] public section

namespace Incidence.ChartObstruction

open Set Linearized TwoChart
open scoped ENat

noncomputable section

/-- Exponents both inside the degree window and in the image of the
actual correction map. -/
def repairableExponent (w k : ℕ) (e : ℤ) : Prop :=
  (-(w : ℤ) - k ≤ e ∧ e ≤ (k : ℤ)) ∧ e ∉ range (gapExponent w)

local instance (w k : ℕ) (e : ℤ) : Decidable (repairableExponent w k e) :=
  Classical.propDecidable _

def cutoff (w k : ℕ) (r : LaurentRow) : LaurentRow :=
  r.filter (repairableExponent w k)

theorem cutoff_apply (w k : ℕ) (r : LaurentRow) (e : ℤ) :
    cutoff w k r e = (if repairableExponent w k e then r e else 0) := by
  exact Finsupp.filter_apply (f := r) (p := repairableExponent w k) e

theorem cutoff_gap (w k : ℕ) (r : LaurentRow) : gap w (cutoff w k r) = 0 := by
  ext j
  rw [gap_apply, cutoff_apply]
  simp [repairableExponent]

theorem cutoff_window (w k : ℕ) (r : LaurentRow) : cutoff w k r ∈ rowWindow w k := by
  classical
  rw [rowWindow, Finsupp.mem_supported']
  intro e he
  rw [cutoff_apply, ite_eq_right (fun h => he h.1)]

theorem correction_zero_off {w k : ℕ} (hw : 0 < w)
    (d : (weightedLaurent w).Corrections) (hd : d ∈ laurentBudget w k)
    {e : ℤ} (he : ¬ repairableExponent w k e) :
    overlapRow w ((weightedLaurent w).kernelDifference d) e = 0 := by
  let r := overlapRow w ((weightedLaurent w).kernelDifference d)
  have hr : r ∈ rowWindow w k := hd
  have hg : gap w r = 0 :=
    (weighted_range_iff hw ((weightedLaurent w).kernelDifference d)).mp ⟨d, rfl⟩
  by_cases h : -(w : ℤ) - k ≤ e ∧ e ≤ (k : ℤ)
  · have hm : e ∈ range (gapExponent w) := by
      by_contra hn
      exact he ⟨h, hn⟩
    obtain ⟨j, rfl⟩ := hm
    have hz := congrFun hg j
    rwa [gap_apply] at hz
  · rw [rowWindow, Finsupp.mem_supported'] at hr
    exact hr e h

def ResidualWithin (w k : ℕ) (x : (weightedLaurent w).LocalPairs) (ε : ℝ) : Prop :=
  ∃ d ∈ laurentBudget w k,
    RowBound (overlapRow w ((weightedLaurent w).localDifference x) -
      overlapRow w ((weightedLaurent w).kernelDifference d)) ε

/-- The canonical cutoff is an actual correction, not merely a formal row. -/
theorem cutoff_lifts {w : ℕ} (hw : 0 < w) (k : ℕ) (r : LaurentRow) :
    ∃ d ∈ laurentBudget w k,
      overlapRow w ((weightedLaurent w).kernelDifference d) = cutoff w k r := by
  let target := (overlapRow w).symm (cutoff w k r)
  have htarget : overlapRow w target = cutoff w k r :=
    (overlapRow w).apply_symm_apply _
  have hg : gap w (overlapRow w target) = 0 := by rw [htarget, cutoff_gap]
  obtain ⟨d, hd⟩ := (weighted_range_iff hw target).mpr hg
  have he : overlapRow w ((weightedLaurent w).kernelDifference d) = cutoff w k r :=
    (congrArg (overlapRow w) hd).trans htarget
  exact ⟨d, show overlapRow w ((weightedLaurent w).kernelDifference d) ∈ rowWindow w k by
    rw [he]; exact cutoff_window w k r, he⟩

theorem residual_iff_off_window {w : ℕ} (hw : 0 < w) (k : ℕ)
    (x : (weightedLaurent w).LocalPairs) {ε : ℝ} (he : 0 ≤ ε) :
    ResidualWithin w k x ε ↔
      ∀ e, ¬ repairableExponent w k e →
        ‖overlapRow w ((weightedLaurent w).localDifference x) e‖ ≤ ε := by
  classical
  let r := overlapRow w ((weightedLaurent w).localDifference x)
  constructor
  · rintro ⟨d, hd, h⟩ e hnot
    simpa only [Finsupp.sub_apply, correction_zero_off hw d hd hnot, sub_zero] using h e
  · intro h
    obtain ⟨d, hd, hcut⟩ := cutoff_lifts hw k r
    refine ⟨d, hd, fun e => ?_⟩
    change ‖r e - overlapRow w ((weightedLaurent w).kernelDifference d) e‖ ≤ ε
    rw [hcut, cutoff_apply]
    by_cases hp : repairableExponent w k e
    · simpa only [ite_eq_left hp, sub_self, norm_zero] using he
    · simpa only [ite_eq_right hp, sub_zero] using h e hp

/-- The same actual budget correction minimizes each coefficient's residual
simultaneously. This controls every finite-box maximum as well. -/
theorem cutoff_pointwise_optimal {w : ℕ} (hw : 0 < w) (k : ℕ) (r : LaurentRow) :
    ∃ d ∈ laurentBudget w k, ∀ c ∈ laurentBudget w k, ∀ e,
      ‖(r - overlapRow w ((weightedLaurent w).kernelDifference d)) e‖ ≤
        ‖(r - overlapRow w ((weightedLaurent w).kernelDifference c)) e‖ := by
  obtain ⟨d, hd, hc⟩ := cutoff_lifts hw k r
  refine ⟨d, hd, fun c hb e => ?_⟩
  rw [Finsupp.sub_apply, hc, cutoff_apply, Finsupp.sub_apply]
  by_cases h : repairableExponent w k e
  · rw [ite_eq_left h, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [ite_eq_right h, correction_zero_off hw c hb h]

theorem residual_zero_iff (w k : ℕ) (x : (weightedLaurent w).LocalPairs) :
    ResidualWithin w k x 0 ↔ (weightedLaurent w).Correctable (laurentBudget w k) x := by
  rw [correctable_iff_mem]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, (overlapRow w).injective ?_⟩
    ext e
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (h e))).symm
  · rintro ⟨d, hd, eq⟩
    exact ⟨d, hd, fun e => by simp [eq]⟩

theorem residual_mono {w k l : ℕ} {x : (weightedLaurent w).LocalPairs}
    {ε δ : ℝ} (hb : k ≤ l) (he : ε ≤ δ)
    (h : ResidualWithin w k x ε) : ResidualWithin w l x δ := by
  obtain ⟨d, hd, hr⟩ := h
  exact ⟨d, laurentBudget_mono w hb hd, fun e => (hr e).trans he⟩

def residualCost (w : ℕ) (x : (weightedLaurent w).LocalPairs) (ε : ℝ) : ℕ∞ := by
  classical
  exact if h : ∃ k, ResidualWithin w k x ε then (Nat.find h : ℕ∞) else ⊤

theorem residualCost_le_iff (w k : ℕ) (x : (weightedLaurent w).LocalPairs) (ε : ℝ) :
    residualCost w x ε ≤ (k : ℕ∞) ↔ ResidualWithin w k x ε := by
  classical
  unfold residualCost
  split
  · rename_i h
    exact ⟨fun hk => residual_mono (ENat.natCast_le_natCast.mp hk) le_rfl (Nat.find_spec h),
      fun hk => ENat.natCast_le_natCast.mpr (Nat.find_min' h hk)⟩
  · rename_i h
    exact ⟨fun he => (ENat.natCast_ne_top k (top_le_iff.mp he)).elim,
      fun he => (h ⟨k, he⟩).elim⟩

theorem residualCost_zero (w : ℕ) (x : (weightedLaurent w).LocalPairs) :
    residualCost w x 0 = (weightedLaurent w).correctionCost (laurentBudget w) x := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  exact (residualCost_le_iff w k x 0).trans
    ((residual_zero_iff w k x).trans (correctionCost_le_iff _ (laurentBudget_mono w) _ _).symm)

theorem some_residual_budget_iff {w : ℕ} (hw : 0 < w)
    (x : (weightedLaurent w).LocalPairs) {ε : ℝ} (he : 0 ≤ ε) :
    (∃ k, ResidualWithin w k x ε) ↔
      ∀ j, ‖gap w (overlapRow w ((weightedLaurent w).localDifference x)) j‖ ≤ ε := by
  let r := overlapRow w ((weightedLaurent w).localDifference x)
  constructor
  · rintro ⟨k, hk⟩ j
    rw [gap_apply]
    exact (residual_iff_off_window hw k x he).mp hk (gapExponent w j)
      (fun h => h.2 (mem_range_self j))
  · intro hg
    let k := r.support.sup Int.natAbs
    refine ⟨k, (residual_iff_off_window hw k x he).mpr fun e hnot => ?_⟩
    by_cases h : e ∈ range (gapExponent w)
    · obtain ⟨j, rfl⟩ := h
      simpa only [gap_apply] using hg j
    · have hz : r e = 0 := by
        by_contra hn
        have hm : e.natAbs ≤ k := Finset.le_sup (Finsupp.mem_support_iff.mpr hn)
        exact hnot ⟨⟨by omega, by omega⟩, h⟩
      change ‖r e‖ ≤ ε
      rw [hz, norm_zero]
      exact he

theorem residualCost_attained (w : ℕ) (x : (weightedLaurent w).LocalPairs) {ε : ℝ} {k : ℕ}
    (h : residualCost w x ε = (k : ℕ∞)) :
    ResidualWithin w k x ε ∧ ∀ l < k, ¬ ResidualWithin w l x ε := by
  refine ⟨(residualCost_le_iff w k x ε).mp h.le, fun l hl hc => ?_⟩
  have he := (residualCost_le_iff w l x ε).mpr hc
  rw [h] at he
  exact (not_le_of_gt hl) (ENat.natCast_le_natCast.mp he)

theorem residualCost_top_iff {w : ℕ} (hw : 0 < w) (x : (weightedLaurent w).LocalPairs)
    {ε : ℝ} (he : 0 ≤ ε) :
    residualCost w x ε = ⊤ ↔
      ∃ j, ε < ‖gap w (overlapRow w ((weightedLaurent w).localDifference x)) j‖ := by
  classical
  unfold residualCost
  by_cases h : ∃ k, ResidualWithin w k x ε
  · rw [dite_eq_left h]
    simp only [ENat.natCast_ne_top, false_iff]
    rintro ⟨j, hj⟩
    exact (not_le_of_gt hj) ((some_residual_budget_iff hw x he).mp h j)
  · rw [dite_eq_right h]
    simp only [true_iff]
    have hn := mt (some_residual_budget_iff hw x he).mpr h
    push Not at hn
    exact hn

theorem gap_residual_lower {w k : ℕ} (hw : 0 < w) {g : GapVector w}
    {p : Polynomial ℂ × Polynomial ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ResidualWithin w k (markedRows w g p) ε) (j : Fin (w - 1)) :
    ‖g j‖ ≤ ε := by
  have hb := (residual_iff_off_window hw k _ he).mp h (gapExponent w j)
    (fun h => h.2 (mem_range_self j))
  rw [← gap_apply, markedRows_difference, map_add, gap_insertGap, gap_rowDifference hw,
    add_zero] at hb
  exact hb

theorem projected_residual {k : ℕ} {x : (weightedLaurent 3).LocalPairs} {ε : ℝ}
    (he : 0 ≤ ε) (h : ResidualWithin 3 k x ε) :
    ResidualWithin 3 k (projectLocalPairs 3 retainFirstGap x) ε := by
  obtain ⟨d, hd, hrow⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [projectLocalPairs_difference (by decide), ← project_kernelDifference_fixed (by decide) retainFirstGap d]
  exact weight_three_row_error _ _ he hrow

theorem firstMonomial_row (n : ℕ) (e : ℤ) :
    firstRow (Polynomial.monomial n (1 : ℂ)) e = if e = (n : ℤ) then 1 else 0 := by
  by_cases he : 0 ≤ e
  · rw [← Int.toNat_of_nonneg he, firstRow_nat, Polynomial.coeff_monomial]
    by_cases h : e.toNat = n
    · simp [h]
    · have hn : (e.toNat : ℤ) ≠ (n : ℤ) := by exact_mod_cast h
      simp [h, max_eq_left he, show e ≠ (n : ℤ) by omega]
  · have hn : e ≠ (n : ℤ) := by omega
    rw [firstRow_neg _ (by omega), ite_eq_right hn]

/-- A marked unit coefficient can be left unrepaired at tolerance one.
Below one, a budget less than its exponent cannot change it. -/
theorem monomial_residual_threshold {w : ℕ} (hw : 0 < w) (k n : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ResidualWithin w k (markedRows w 0 (Polynomial.monomial n 1, 0)) ε ↔
      n ≤ k ∨ 1 ≤ ε := by
  have hr (e : ℤ) :
      overlapRow w ((weightedLaurent w).localDifference
        (markedRows w 0 (Polynomial.monomial n 1, 0))) e =
        if e = (n : ℤ) then 1 else 0 := by
    rw [markedRows_difference, map_zero, zero_add, rowDifference_apply, map_zero,
      Finsupp.zero_apply, sub_zero, firstMonomial_row]
  rw [residual_iff_off_window hw k _ he]
  constructor
  · intro h
    by_cases hk : n ≤ k
    · exact Or.inl hk
    · have hc := h (n : ℤ) (fun ht => hk (by exact_mod_cast ht.1.2))
      rw [hr, ite_eq_left rfl, norm_one] at hc
      exact Or.inr hc
  · rintro (hk | hε) e hbad
    · have hn : e ≠ (n : ℤ) := by
        intro hh
        subst e
        apply hbad
        refine ⟨⟨by omega, by exact_mod_cast hk⟩, ?_⟩
        rintro ⟨j, hj⟩
        unfold gapExponent at hj
        omega
      simpa only [hr, ite_eq_right hn, norm_zero] using he
    · rw [hr]
      split
      · simpa only [norm_one] using hε
      · simpa only [norm_zero] using he


end

end Incidence.ChartObstruction
