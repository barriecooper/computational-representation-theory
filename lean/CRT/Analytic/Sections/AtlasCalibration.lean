module

public import CRT.Analytic.Sections.BudgetedCover
public import CRT.Representations.Sections.Atlas

@[expose] public section

namespace Incidence.MELAtlas

open Set Complex MELMaximalExtensions
open scoped ENat

def patch (j : Fin 2) : Set ℂ := if j = 0 then upperCut else lowerCut

theorem patch_zero : patch 0 = upperCut := ite_eq_left rfl

theorem patch_one : patch 1 = lowerCut := ite_eq_right (by decide)

theorem cover (z : ℂ) (hz : z ∈ punctured) : ∃ j, z ∈ patch j := by
  rw [← cut_union] at hz
  rcases hz with h | h
  · exact ⟨0, patch_zero ▸ h⟩
  · exact ⟨1, patch_one ▸ h⟩

noncomputable def template : MELTemplate := ⟨_, melLogPowerCircuit (m := 8) (by decide)⟩

theorem template_cost : melClass.cost template = 2 := MELCircuit.chain_cost _ _

noncomputable def assignment (j : Fin 2) :
    template.circuit.Assignment (patch j) (fun z => z ^ 8) := by
  by_cases h : j = 0
  · subst j
    exact mel8UpperAssignment
  · have he : j = 1 := by omega
    subst j
    exact mel8LowerAssignment

noncomputable def atlas : melClass.Atlas (Fin 2) punctured (fun z => z ^ 8) where
  patch := patch
  subset j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [patch_zero, ← cut_union]; exact subset_union_left
    · rw [patch_one, ← cut_union]; exact subset_union_right
  cover := cover
  template _ := template
  realizes j := ⟨assignment j⟩

theorem atlas_open (j : Fin 2) : IsOpen (atlas.patch j) := by
  change IsOpen (patch j)
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [patch_zero]; exact rotatedSlit_open _
  · rw [patch_one]; exact rotatedSlit_open _

theorem atlas_accounting :
    atlas.chartCount = 2 ∧ atlas.maxChart = 2 ∧ atlas.storage = 4 ∧
      melClass.cost template = 2 := by
  refine ⟨rfl, ?_, ?_, template_cost⟩
  · apply le_antisymm ((atlas.maxChart_le_iff 2).mpr fun _ => template_cost.le)
    have h := (atlas.maxChart_le_iff atlas.maxChart).mp le_rfl 0
    simpa only [atlas, template_cost] using h
  · simp [WitnessClass.Atlas.storage, atlas, template_cost]

/-- Mathematical selection by slit membership. Its decidability is classical. -/
noncomputable def select (z : punctured) : Fin 2 := by
  classical
  exact if z.val ∈ upperCut then 0 else 1

theorem select_mem (z : punctured) : z.val ∈ patch (select z) := by
  classical
  unfold select
  by_cases h : z.val ∈ upperCut
  · rwa [ite_eq_left h, patch_zero]
  · rw [ite_eq_right h, patch_one]
    have hz : z.val ∈ upperCut ∪ lowerCut := cut_union.symm ▸ z.property
    exact hz.resolve_left h

theorem selected_readout (z : punctured) :
    (template.circuit.outputScale : ℂ) * (assignment (select z)).value template.circuit.output z.val = z.val ^ 8 :=
  (assignment (select z)).readout _ (select_mem z)

/-- Keep the input and all actual wire values in the internal state. -/
noncomputable def wireSpan : BoundarySpan ℂ ℂ :=
  ⟨ℂ × (template.Vertex → ℂ), Prod.fst,
    fun state => (template.circuit.outputScale : ℂ) * state.2 template.circuit.output⟩

noncomputable def wireFamily : wireSpan.ObservableFamily patch :=
  ⟨fun j => ⟨fun z => (z.val, fun v => (assignment j).value v z.val), rfl⟩,
    fun i j z hi hj => ((assignment i).readout z hi).trans ((assignment j).readout z hj).symm⟩

theorem wireFamily_total (z : ⋃ j, patch j) : wireFamily.total wireSpan patch z = z.val ^ 8 := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp z.property
  exact (wireFamily.total_patch wireSpan patch j ⟨z.val, hj⟩).trans ((assignment j).readout _ hj)

theorem wireFamily_no_internal_descent :
    ¬ ∃ s : wireSpan.CoverFamily patch, s.val = wireFamily.val := by
  rintro ⟨s, hs⟩
  obtain ⟨_, _, _, _, hmem, hne⟩ := mel8_two_cut_wire_comparison
  have hu : (-1 : ℂ) ∈ patch 0 := patch_zero ▸ hmem.1
  have hl : (-1 : ℂ) ∈ patch 1 := patch_one ▸ hmem.2
  have he := s.property 0 1 (-1) hu hl
  rw [hs] at he
  apply hne
  have hv := congrArg (fun state : ℂ × (template.Vertex → ℂ) => state.2 (1 : Fin 3)) he
  simpa [wireFamily, assignment, patch_zero, patch_one] using hv

theorem calibration :
    melClass.finiteOpenAtlasCost punctured (fun z => z ^ 8) = 2 ∧
    melClass.intrinsic punctured (fun z => z ^ 8) = 3 := by
  refine ⟨le_antisymm ?_ ?_, mel_power8_global_cost⟩
  · exact (melClass.finiteOpenAtlasCost_le_iff 2).mpr
      ⟨2, atlas, atlas_open, atlas_accounting.2.1.le⟩
  · by_contra! h
    have hk : melClass.finiteOpenAtlasCost punctured (fun z => z ^ 8) ≤ (1 : ℕ∞) := by
      simpa using (ENat.lt_add_one_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mp h
    have he := melClass.finiteOpenAtlasWithin_localCost 1
      ((melClass.finiteOpenAtlasCost_le_iff 1).mp hk)
    rw [mel_power8_local_cost] at he
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) he

end Incidence.MELAtlas
