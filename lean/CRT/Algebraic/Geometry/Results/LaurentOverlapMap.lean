module

public import CRT.Algebraic.Geometry.Results.ApproximateLaurent
public import CRT.Algebraic.Deformation.Lifting.OverlapMaps

@[expose] public section

namespace Incidence.ChartObstruction

open Linearized

noncomputable section

/-- The actual weighted Laurent rows, with the correction map transported
through the existing overlap frame. -/
def rowComplex (w : ℕ) :
    OverlapComplex ℂ (Polynomial ℂ × Polynomial ℂ) LaurentRow LaurentRow :=
  ⟨rowDifference w, 0, LinearMap.zero_comp _⟩

def rowProjection : OverlapComplex.Hom (rowComplex 3) (rowComplex 3) where
  f₀ := LinearMap.id
  f₁ := projectOverlapRow 3 retainFirstGap
  f₂ := LinearMap.id
  map₀ := by
    apply LinearMap.ext
    intro p
    exact (projectOverlapRow_fixed _ (gap_rowDifference (by decide) p)).symm
  map₁ := by simp [rowComplex]

def onGaps (w : ℕ) : (rowComplex w).Z1 →ₗ[ℂ] GapVector w :=
  (gap w).comp (LinearMap.ker (rowComplex w).d₁).subtype

theorem onGaps_kernel {w : ℕ} (hw : 0 < w) :
    LinearMap.range (rowComplex w).boundary = LinearMap.ker (onGaps w) := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact LinearMap.mem_ker.mpr (gap_rowDifference hw p)
  · intro h
    have hz : z.val ∈ LinearMap.ker (gap w) := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp h)
    rw [← range_rowDifference hw] at hz
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, Subtype.ext hp⟩

def gapH1 {w : ℕ} (hw : 0 < w) : (rowComplex w).H1 ≃ₗ[ℂ] GapVector w :=
  (Submodule.quotEquivOfEq _ _ (onGaps_kernel hw)).trans
    ((onGaps w).quotKerEquivOfSurjective fun g =>
      ⟨⟨insertGap w g, LinearMap.mem_ker.mpr rfl⟩, gap_insertGap w g⟩)

theorem projection_h1 (z : (rowComplex 3).H1) :
    gapH1 (w := 3) (by decide) (rowProjection.h1 z) =
      retainFirstGap (gapH1 (w := 3) (by decide) z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    exact projectOverlapRow_gap 3 retainFirstGap (Subtype.val z)

theorem projection_loses_class :
    let g : GapVector 3 := Pi.single (1 : Fin 2) 1
    let z := (gapH1 (w := 3) (by decide)).symm g
    z ≠ 0 ∧ rowProjection.h1 z = 0 := by
  intro g z
  have hz : gapH1 (w := 3) (by decide) z = g := LinearEquiv.apply_symm_apply _ _
  constructor
  · intro h
    rw [h, map_zero] at hz
    have he := congrFun hz (1 : Fin 2)
    simp [g] at he
  · apply (gapH1 (w := 3) (by decide)).injective
    rw [projection_h1, hz, map_zero]
    exact retainFirstGap_effect.2

theorem projection_retains_class :
    let g : GapVector 3 := Pi.single (0 : Fin 2) 1
    let z := (gapH1 (w := 3) (by decide)).symm g
    z ≠ 0 ∧ rowProjection.h1 z = z := by
  intro g z
  have hz : gapH1 (w := 3) (by decide) z = g := LinearEquiv.apply_symm_apply _ _
  constructor
  · intro h
    rw [h, map_zero] at hz
    have he := congrFun hz (0 : Fin 2)
    simp [g] at he
  · apply (gapH1 (w := 3) (by decide)).injective
    rw [projection_h1, hz]
    exact retainFirstGap_effect.1

end

end Incidence.ChartObstruction
