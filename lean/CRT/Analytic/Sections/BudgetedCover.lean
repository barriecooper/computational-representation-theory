module

public import CRT.Analytic.Sections
public import CRT.Representations.Sections.Cover
public import CRT.Analytic.MEL.Results.PowerEight
public import CRT.Analytic.MEL.MaximalExtensions

@[expose] public section

namespace Incidence

open Set Complex BoundarySpan MELMaximalExtensions

/-- The fixed coordinate presentation with a specified readout. -/
def coordinateSpan (p b : ℂ → ℂ) : BoundarySpan ℂ ℂ := ⟨ℂ, p, b⟩

/-- Regularity is asserted on the domain. Values of a total extension
outside that domain are not part of a section. -/
def HolomorphicOn (p b : ℂ → ℂ) (U : Set ℂ) (s : (coordinateSpan p b).On U) : Prop :=
  ∃ t : ℂ → ℂ, IsHolomorphicSection p U t ∧ ∀ x : U, t x.val = s.val x

theorem holomorphic_restrictOn {p b : ℂ → ℂ} {U V : Set ℂ} (h : V ⊆ U)
    {s : (coordinateSpan p b).On U} (hs : HolomorphicOn p b U s) :
    HolomorphicOn p b V ((coordinateSpan p b).restrictOn h s) := by
  obtain ⟨t, hreg, he⟩ := hs
  exact ⟨t, hreg.restrict h, fun x => he ⟨x.val, h x.property⟩⟩

noncomputable def holomorphicCoverEquiv {ι : Type*} (p b : ℂ → ℂ)
    (D : ι → Set ℂ) (ho : ∀ i, IsOpen (D i)) :
    {s : (coordinateSpan p b).On (⋃ i, D i) // HolomorphicOn p b (⋃ i, D i) s} ≃
      {s : (coordinateSpan p b).CoverFamily D // ∀ i, HolomorphicOn p b (D i) (s.val i)} := by
  apply Equiv.subtypeEquiv ((coordinateSpan p b).coverEquiv D)
  intro s
  constructor
  · exact fun h i => holomorphic_restrictOn (subset_iUnion D i) h
  · intro h
    choose t ht he using h
    have agree (i j : ι) : EqOn (t i) (t j) (D i ∩ D j) := by
      intro x hx
      exact (he i ⟨x, hx.1⟩).trans (he j ⟨x, hx.2⟩).symm
    obtain ⟨u, hu, hpatch, _⟩ := glue_holomorphic_sections D t ho ht agree
    refine ⟨u, hu, fun x => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact (hpatch i hi).trans (he i ⟨x.val, hi⟩)

/-- The actual wire-one data in the fixed log/exp template cannot agree on a
cover of the punctured plane, although every displayed readout is the same. -/
theorem mel8_log_power_cover_incompatible {ι : Type*} (D : ι → Set ℂ)
    (ho : ∀ i, IsOpen (D i)) (cover : (⋃ i, D i) = punctured)
    {l : ι → ℂ → ℂ} (hs : ∀ i, IsHolomorphicSection exp (D i) (l i)) :
    ¬ ∀ i j, EqOn
      ((melLogPowerAssignment (m := 8) (by decide) (hs i)).value 1)
      ((melLogPowerAssignment (m := 8) (by decide) (hs j)).value 1) (D i ∩ D j) := by
  intro h
  apply no_compatible_log_cover D l ho hs cover
  intro i j
  have he := h i j
  rw [melLogPowerAssignment_value, melLogPowerAssignment_value] at he
  exact he

noncomputable def mel8UpperAssignment :=
  melLogPowerAssignment (m := 8) (by decide) (rotatedLog_section I_ne_zero)

noncomputable def mel8LowerAssignment :=
  melLogPowerAssignment (m := 8) (by decide) (rotatedLog_section (neg_ne_zero.mpr I_ne_zero))

/-- Two explicit open cuts cover the domain. Their selected actual wires
agree on the seed and differ at a point in the overlap. -/
theorem mel8_two_cut_wire_comparison :
    IsOpen upperCut ∧ IsOpen lowerCut ∧ upperCut ∪ lowerCut = punctured ∧
    EqOn (mel8UpperAssignment.value 1) (mel8LowerAssignment.value 1) rightSeed ∧
    (-1 : ℂ) ∈ upperCut ∩ lowerCut ∧
      mel8UpperAssignment.value 1 (-1) ≠ mel8LowerAssignment.value 1 (-1) :=
  ⟨rotatedSlit_open _, rotatedSlit_open _, cut_union, branches_agree_on_seed, overlap_disagreement⟩

/-- The finite two-patch cover admits budget two on every patch. The
classification independently excludes a two-gate global realization in
the whole class, even if the template is changed. -/
theorem mel8_two_cut_budget_gap :
    upperCut ∪ lowerCut = punctured ∧
      melClass.Within upperCut (fun z => z ^ 8) 2 ∧
      melClass.Within lowerCut (fun z => z ^ 8) 2 ∧
      ¬ melClass.Within (upperCut ∪ lowerCut) (fun z => z ^ 8) 2 := by
  refine ⟨cut_union, rotatedSlit_within_two (by decide) I_ne_zero,
    rotatedSlit_within_two (by decide) (neg_ne_zero.mpr I_ne_zero), ?_⟩
  rw [cut_union]
  intro h
  exact no_global_log_section ((mel_power_within_two_iff_log (by decide)
    punctured_open puncturedPlane_connected Subset.rfl).mp h)

/-- Any cover of the punctured plane by the fixed log/exp template witnesses
gives the local budget bound. The global minimum comes from the existing
three-square construction and two-gate exclusion. -/
theorem mel8_log_cover_cost_separation {ι : Type*} (D : ι → Set ℂ)
    (ho : ∀ i, IsOpen (D i)) (cover : (⋃ i, D i) = punctured)
    {l : ι → ℂ → ℂ} (hs : ∀ i, IsHolomorphicSection exp (D i) (l i)) :
    melClass.localCost punctured (fun z => z ^ 8) ≤ (2 : ENat) ∧
      melClass.intrinsic punctured (fun z => z ^ 8) = 3 := by
  refine ⟨melClass.localCost_le_of_cover D ho ?_ ?_ ?_, mel_power8_global_cost⟩
  · intro i
    rw [← cover]
    exact subset_iUnion D i
  · intro x hx
    rw [← cover] at hx
    exact mem_iUnion.mp hx
  · exact fun i => mel_power_within_two_of_log (by decide) ⟨l i, hs i⟩

/-- The single global three-gate template supplies compatible full wire data
on every patch. Its stored cost is unchanged by the choice of cover. -/
theorem mel8_square_cover_compatible {ι : Type*} (D : ι → Set ℂ) :
    (∀ i (v : Fin 4), EqOn ((melPower8SquareAssignment (⋃ j, D j)).value v)
      ((melPower8SquareAssignment (D i)).value v) (D i)) ∧
    melPower8SquareCircuit.dag.storedGateCount = 3 := by
  refine ⟨?_, melPower8SquareCircuit_cost⟩
  intro i v
  rw [melPower8SquareAssignment_values, melPower8SquareAssignment_values]
  exact fun _ _ => rfl

end Incidence
