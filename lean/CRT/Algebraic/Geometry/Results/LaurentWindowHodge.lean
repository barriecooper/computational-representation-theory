module

public import CRT.Algebraic.Geometry.Results.LaurentOverlapMap
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Incidence.ChartObstruction

open Linearized TwoChart
open scoped BigOperators

noncomputable section

local instance (w k : ℕ) (e : ℤ) : Decidable (repairableExponent w k e) :=
  Classical.propDecidable _

abbrev Window (I : Finset ℤ) := EuclideanSpace ℂ I

/-- The coefficient window is an actual subspace of the Laurent rows via
extension by zero. -/
def windowRow (I : Finset ℤ) : Window I →ₗ[ℂ] LaurentRow :=
  (Finsupp.lmapDomain ℂ ℂ (Subtype.val : I → ℤ)).comp
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ I).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap)

def readWindow (I : Finset ℤ) : LaurentRow →ₗ[ℂ] Window I where
  toFun r := WithLp.toLp 2 (fun e => r e.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem windowRow_apply (I : Finset ℤ) (x : Window I) (e : I) :
    windowRow I x e.val = x e := by
  change Finsupp.mapDomain (Subtype.val : I → ℤ)
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ I).symm ((WithLp.linearEquiv 2 ℂ (I → ℂ)) x)) e.val = _
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℂ ℂ I).apply_symm_apply _) e

theorem windowRow_off (I : Finset ℤ) (x : Window I) (e : ℤ) (he : e ∉ I) :
    windowRow I x e = 0 := by
  change Finsupp.mapDomain (Subtype.val : I → ℤ)
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ I).symm ((WithLp.linearEquiv 2 ℂ (I → ℂ)) x)) e = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j,rfl⟩
  exact he j.property

@[simp] theorem read_windowRow (I : Finset ℤ) (x : Window I) :
    readWindow I (windowRow I x) = x := by
  ext e
  exact windowRow_apply I x e

/-- The finite differential represents exactly those ambient-window
corrections allowed by the original degree budget. -/
def repairDiagonal (I : Finset ℤ) (w k : ℕ) : Window I →ₗ[ℂ] Window I where
  toFun x := WithLp.toLp 2 fun e => if repairableExponent w k e.val then x e else 0
  map_add' x y := by
    ext e
    change (if repairableExponent w k e.val then x e+y e else 0) =
      (if repairableExponent w k e.val then x e else 0) +
      (if repairableExponent w k e.val then y e else 0)
    split <;> simp
  map_smul' c x := by
    ext e
    change (if repairableExponent w k e.val then c*x e else 0) =
      c*(if repairableExponent w k e.val then x e else 0)
    split <;> simp

theorem repairDiagonal_row (I : Finset ℤ) (w k : ℕ) (x : Window I) :
    windowRow I (repairDiagonal I w k x) = cutoff w k (windowRow I x) := by
  ext e
  by_cases he : e ∈ I
  · have hj := windowRow_apply I (repairDiagonal I w k x) ⟨e,he⟩
    rw [hj, cutoff_apply, windowRow_apply I x ⟨e,he⟩]
    rfl
  · rw [windowRow_off I _ e he, cutoff_apply, windowRow_off I _ e he]
    split <;> rfl

theorem repairDiagonal_range_iff (I : Finset ℤ) (w k : ℕ) (x : Window I) :
    x ∈ (repairDiagonal I w k).range ↔
      ∀ e : I, ¬ repairableExponent w k e.val → x e = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ e he
    exact ite_eq_right (fun h => (he h).elim)
  · intro h
    refine ⟨x,?_⟩
    ext e
    change (if repairableExponent w k e.val then x e else 0) = x e
    split
    · rfl
    · exact (h e ‹_›).symm

def windowComplex (I : Finset ℤ) (w k : ℕ) :
    OverlapComplex ℂ (Window I) (Window I) ℂ :=
  ⟨repairDiagonal I w k,0,LinearMap.zero_comp _⟩

def windowResidual (I : Finset ℤ) (w k : ℕ) (x : Window I) : (windowComplex I w k).Z1 :=
  ⟨x-repairDiagonal I w k x,LinearMap.mem_ker.mpr rfl⟩

theorem windowResidual_harmonic (I : Finset ℤ) (w k : ℕ) (x : Window I) :
    windowResidual I w k x ∈ (windowComplex I w k).Harmonic := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨y,rfl⟩
  change inner ℂ (repairDiagonal I w k y) (windowResidual I w k x).val = 0
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro e _
  change inner ℂ (if repairableExponent w k e.val then y e else 0)
    (x e-(if repairableExponent w k e.val then x e else 0)) = 0
  split <;> simp_all

theorem window_harmonic_representative (I : Finset ℤ) (w k : ℕ) (x : Window I) :
    let S := windowComplex I w k
    (S.harmonicEquiv (S.boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩)).val =
      windowResidual I w k x := by
  intro S
  let r : S.Harmonic := ⟨windowResidual I w k x,windowResidual_harmonic I w k x⟩
  suffices h : S.harmonicEquiv (S.boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩) = r by
    exact congrArg Subtype.val h
  apply S.harmonicEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, S.harmonicEquiv_symm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨x, Subtype.ext ?_⟩
  change repairDiagonal I w k x = x-(x-repairDiagonal I w k x)
  abel

/-- The unique finite-window residual is the difference from the original
budgeted Laurent cutoff, as an identity of actual rows. -/
theorem harmonic_row (I : Finset ℤ) (w k : ℕ) (x : Window I) :
    windowRow I (windowResidual I w k x).val =
      windowRow I x - cutoff w k (windowRow I x) := by
  change windowRow I (x-repairDiagonal I w k x) = _
  rw [map_sub, repairDiagonal_row]

theorem actual_window_range {w : ℕ} (hw : 0 < w) (I : Finset ℤ) (k : ℕ) (x : Window I) :
    x ∈ (repairDiagonal I w k).range ↔
      ∃ d ∈ laurentBudget w k, overlapRow w ((weightedLaurent w).kernelDifference d) = windowRow I x := by
  constructor
  · rintro ⟨y,rfl⟩
    simpa only [repairDiagonal_row] using cutoff_lifts hw k (windowRow I y)
  · rintro ⟨d,hd,h⟩
    apply (repairDiagonal_range_iff I w k x).mpr
    intro e he
    rw [← windowRow_apply I x e, ← h]
    exact correction_zero_off hw d hd he

/-- One actual budgeted correction simultaneously attains the finite
Hermitian minimum and all the coefficientwise residual minima. -/
theorem same_actual_minimizer {w : ℕ} (hw : 0 < w) (I : Finset ℤ) (k : ℕ) (x : Window I) :
    ∃ d ∈ laurentBudget w k,
      overlapRow w ((weightedLaurent w).kernelDifference d) = windowRow I (repairDiagonal I w k x) ∧
      (∀ y : Window I, ‖x-repairDiagonal I w k x‖^2 ≤ ‖x-repairDiagonal I w k y‖^2) ∧
      ∀ c ∈ laurentBudget w k, ∀ e,
        ‖(windowRow I x - overlapRow w ((weightedLaurent w).kernelDifference d)) e‖ ≤
          ‖(windowRow I x - overlapRow w ((weightedLaurent w).kernelDifference c)) e‖ := by
  obtain ⟨d,hd,hr⟩ := cutoff_lifts hw k (windowRow I x)
  refine ⟨d,hd,hr.trans (repairDiagonal_row I w k x).symm,?_,?_⟩
  · intro y
    let z : (windowComplex I w k).Z1 := ⟨x,LinearMap.mem_ker.mpr rfl⟩
    have h := ((windowComplex I w k).class_minimum z).2 y |>.1
    rw [window_harmonic_representative I w k x] at h
    exact h
  · intro c hc e
    rw [Finsupp.sub_apply,hr,cutoff_apply,Finsupp.sub_apply]
    by_cases h : repairableExponent w k e
    · rw [ite_eq_left h,sub_self,norm_zero]
      exact norm_nonneg _
    · rw [ite_eq_right h,correction_zero_off hw c hc h]

/-- Apply the existing weight-three row projection and read back the same
coefficient window. The map fixes every allowed boundary. -/
def windowProjection (I : Finset ℤ) (k : ℕ) :
    OverlapComplex.Hom (windowComplex I 3 k) (windowComplex I 3 k) where
  f₀ := LinearMap.id
  f₁ := (readWindow I).comp (rowProjection.f₁.comp (windowRow I))
  f₂ := LinearMap.id
  map₀ := by
    apply LinearMap.ext
    intro x
    change repairDiagonal I 3 k x = readWindow I
      (projectOverlapRow 3 retainFirstGap (windowRow I (repairDiagonal I 3 k x)))
    rw [repairDiagonal_row, projectOverlapRow_fixed retainFirstGap (cutoff_gap 3 k _),
      ← repairDiagonal_row, read_windowRow]
  map₁ := by simp [windowComplex]

theorem window_projection_harmonic (I : Finset ℤ) (k : ℕ) (x : Window I) :
    let S := windowComplex I 3 k
    let z : S.Z1 := ⟨x,LinearMap.mem_ker.mpr rfl⟩
    ((windowProjection I k).harmonicMap S (S.harmonicEquiv (S.boundary.range.mkQ z))).val =
      windowResidual I 3 k ((windowProjection I k).f₁ x) := by
  intro S z
  change (S.harmonicEquiv ((windowProjection I k).h1
    (S.harmonicEquiv.symm (S.harmonicEquiv (S.boundary.range.mkQ z))))).val = _
  rw [LinearEquiv.symm_apply_apply, OverlapComplex.Hom.h1_mk]
  exact window_harmonic_representative I 3 k _


theorem windowRow_read (I : Finset ℤ) (r : LaurentRow) (h : ∀ e, e ∉ I → r e = 0) :
    windowRow I (readWindow I r) = r := by
  ext e
  by_cases hm : e ∈ I
  · exact windowRow_apply I _ ⟨e,hm⟩
  · rw [windowRow_off I _ e hm,h e hm]

theorem insertGap_off {w : ℕ} (g : GapVector w) {e : ℤ} (h : e ∉ Set.range (gapExponent w)) :
    insertGap w g e = 0 := by
  exact Finsupp.mapDomain_of_notMem_range _ _ h

/-- The comparison to the full Laurent quotient keeps precisely the gap
coordinates, even when the finite budget leaves further residuals. -/
def windowToLaurent {w : ℕ} (hw : 0 < w) (I : Finset ℤ) (k : ℕ) :
    (windowComplex I w k).H1 →ₗ[ℂ] (rowComplex w).H1 :=
  let S := windowComplex I w k
  S.boundary.range.liftQ ((gapH1 hw).symm.toLinearMap.comp
    ((gap w).comp ((windowRow I).comp S.Z1.subtype))) (by
      rintro _ ⟨y,rfl⟩
      change (gapH1 hw).symm (gap w (windowRow I (repairDiagonal I w k y))) = 0
      rw [repairDiagonal_row,cutoff_gap,map_zero])

theorem windowToLaurent_mk {w : ℕ} (hw : 0 < w) (I : Finset ℤ) (k : ℕ) (x : Window I) :
    gapH1 hw (windowToLaurent hw I k
      ((windowComplex I w k).boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩)) =
      gap w (windowRow I x) := LinearEquiv.apply_symm_apply _ _

theorem windowToLaurent_surjective {w : ℕ} (hw : 0 < w) (I : Finset ℤ) (k : ℕ)
    (hI : ∀ i, gapExponent w i ∈ I) : Function.Surjective (windowToLaurent hw I k) := by
  intro z
  let g := gapH1 hw z
  let x := readWindow I (insertGap w g)
  refine ⟨(windowComplex I w k).boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩,?_⟩
  apply (gapH1 hw).injective
  rw [windowToLaurent_mk,show windowRow I x = insertGap w g from
    windowRow_read I _ (fun e he => insertGap_off g (by
      rintro ⟨i,rfl⟩
      exact he (hI i))),gap_insertGap]

theorem windowProjection_row (I : Finset ℤ) (k : ℕ)
    (hI : ∀ i, gapExponent 3 i ∈ I) (x : Window I) :
    windowRow I ((windowProjection I k).f₁ x) =
      rowProjection.f₁ (windowRow I x) := by
  apply windowRow_read
  intro e he
  have hgap : e ∉ Set.range (gapExponent 3) := by
    rintro ⟨i,rfl⟩
    exact he (hI i)
  change (windowRow I x - insertGap 3 (gap 3 (windowRow I x)) +
    insertGap 3 (retainFirstGap (gap 3 (windowRow I x)))) e = 0
  rw [Finsupp.add_apply,Finsupp.sub_apply,windowRow_off I _ e he,
    insertGap_off _ hgap,insertGap_off _ hgap]
  simp

theorem windowProjection_on_full_quotient (I : Finset ℤ) (k : ℕ)
    (hI : ∀ i, gapExponent 3 i ∈ I) (z : (windowComplex I 3 k).H1) :
    windowToLaurent (by decide) I k ((windowProjection I k).h1 z) =
      rowProjection.h1 (windowToLaurent (by decide) I k z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
    apply (gapH1 (w := 3) (by decide)).injective
    change gapH1 (by decide) (windowToLaurent (by decide) I k
      ((windowProjection I k).h1 ((windowComplex I 3 k).boundary.range.mkQ z))) = _
    rw [OverlapComplex.Hom.h1_mk,projection_h1]
    change gapH1 (by decide : 0 < 3) (windowToLaurent (by decide) I k
      ((windowComplex I 3 k).boundary.range.mkQ
        ⟨(windowProjection I k).f₁ z.val,LinearMap.mem_ker.mpr rfl⟩)) =
        retainFirstGap (gapH1 (by decide : 0 < 3) (windowToLaurent (by decide) I k
          ((windowComplex I 3 k).boundary.range.mkQ ⟨z.val,LinearMap.mem_ker.mpr rfl⟩)))
    rw [windowToLaurent_mk,windowToLaurent_mk,windowProjection_row I k hI]
    exact projectOverlapRow_gap 3 retainFirstGap _

theorem rowProjection_single_erasure (r : LaurentRow) (e : ℤ) :
    rowProjection.f₁ r e = if e = gapExponent 3 1 then 0 else r e := by
  change (r-insertGap 3 (gap 3 r)+insertGap 3 (retainFirstGap (gap 3 r))) e = _
  rw [Finsupp.add_apply,Finsupp.sub_apply]
  by_cases h : e ∈ Set.range (gapExponent 3)
  · obtain ⟨i,rfl⟩ := h
    have h₀ := congrFun (gap_insertGap 3 (gap 3 r)) i
    have h₁ := congrFun (gap_insertGap 3 (retainFirstGap (gap 3 r))) i
    rw [gap_apply] at h₀ h₁
    rw [h₀,h₁,← gap_apply]
    fin_cases i <;> simp [retainFirstGap,gapExponent]
  · rw [insertGap_off _ h,insertGap_off _ h,sub_zero,add_zero,
      ite_eq_right (fun he => (h ⟨1,he.symm⟩).elim)]

theorem window_projection_nonexpansive (I : Finset ℤ) (k : ℕ) (x : Window I) :
    ‖(windowProjection I k).f₁ x‖ ≤ ‖x‖ := by
  have he (e : I) :
      (windowProjection I k).f₁ x e = if e.val = gapExponent 3 1 then 0 else x e := by
    change rowProjection.f₁ (windowRow I x) e.val = _
    rw [rowProjection_single_erasure,windowRow_apply]
  have hh : ‖(windowProjection I k).f₁ x‖^2 ≤ ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro e _
    rw [he]
    split
    · rw [norm_zero,zero_pow (by decide)]
      exact sq_nonneg _
    · exact le_rfl
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hh

theorem harmonic_projection_nonexpansive (I : Finset ℤ) (k : ℕ)
    (h : (windowComplex I 3 k).Harmonic) :
    ‖(windowProjection I k).harmonicMap (windowComplex I 3 k) h‖ ≤ ‖h‖ := by
  have hb (x : Window I) : ‖(windowProjection I k).f₁ x‖ ≤ 1 * ‖x‖ := by
    simpa only [one_mul] using window_projection_nonexpansive I k x
  simpa only [one_mul] using OverlapComplex.Hom.harmonicMap_bound _ _ 1 hb h

/-- The image of an inserted gap row carries no budget-repairable
coordinate, and hence already is the harmonic representative. -/
def gapWindowHarmonic (I : Finset ℤ) (k : ℕ) (g : GapVector 3) :
    (windowComplex I 3 k).Harmonic :=
  ⟨windowResidual I 3 k (readWindow I (insertGap 3 g)),
    windowResidual_harmonic I 3 k _⟩

theorem gapWindowHarmonic_value (I : Finset ℤ) (k : ℕ) (g : GapVector 3) :
    (gapWindowHarmonic I k g).val.val = readWindow I (insertGap 3 g) := by
  have hz : repairDiagonal I 3 k (readWindow I (insertGap 3 g)) = 0 := by
    ext e
    change (if repairableExponent 3 k e.val then insertGap 3 g e.val else 0) = 0
    split
    · exact insertGap_off g ‹repairableExponent 3 k e.val›.2
    · rfl
  change readWindow I (insertGap 3 g) - _ = _
  rw [hz,sub_zero]

theorem gapWindowHarmonic_projection (I : Finset ℤ) (k : ℕ)
    (hI : ∀ i, gapExponent 3 i ∈ I) (g : GapVector 3) :
    (windowProjection I k).harmonicMap (windowComplex I 3 k)
      (gapWindowHarmonic I k g) = gapWindowHarmonic I k (retainFirstGap g) := by
  let S := windowComplex I 3 k
  rw [OverlapComplex.Hom.harmonicMap_apply]
  apply Subtype.ext
  have hh : (windowProjection I k).cocycles (gapWindowHarmonic I k g).val =
      (gapWindowHarmonic I k (retainFirstGap g)).val := by
    apply Subtype.ext
    change (windowProjection I k).f₁ (gapWindowHarmonic I k g).val.val = _
    rw [gapWindowHarmonic_value,gapWindowHarmonic_value]
    change readWindow I (rowProjection.f₁ (windowRow I (readWindow I (insertGap 3 g)))) = _
    rw [windowRow_read I _ (fun e he => insertGap_off g (by
      rintro ⟨j,rfl⟩
      exact he (hI j)))]
    exact congrArg (readWindow I) (projectOverlapRow_insert 3 retainFirstGap g)
  rw [hh]
  exact congrArg Subtype.val ((S.harmonicEquiv_mk _).symm.trans
    (by rw [← S.harmonicEquiv_symm, LinearEquiv.apply_symm_apply]))

theorem gapWindowHarmonic_nonzero (I : Finset ℤ) (k : ℕ)
    (hI : ∀ i, gapExponent 3 i ∈ I) (g : GapVector 3) (hg : g ≠ 0) :
    gapWindowHarmonic I k g ≠ 0 := by
  intro h
  apply hg
  funext j
  have hy := congrArg (fun t : (windowComplex I 3 k).Harmonic =>
    t.val.val ⟨gapExponent 3 j,hI j⟩) h
  change (gapWindowHarmonic I k g).val.val ⟨gapExponent 3 j,hI j⟩ = 0 at hy
  rw [gapWindowHarmonic_value] at hy
  have he := congrFun (gap_insertGap 3 g) j
  rw [gap_apply] at he
  exact he.symm.trans hy


/-- A genuine finite-budget class can disappear in the full Laurent
quotient. The exponent one is outside budget zero and outside the gap. -/
theorem finite_budget_class_disappears :
    let I : Finset ℤ := {1}
    let S := windowComplex I 3 0
    let x : Window I := WithLp.toLp 2 (fun _ => 1)
    let z := S.boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩
    z ≠ 0 ∧ windowToLaurent (by decide : 0 < 3) I 0 z = 0 := by
  intro I S x z
  constructor
  · intro hz
    have h : (⟨x,LinearMap.mem_ker.mpr rfl⟩ : S.Z1) ∈ S.boundary.range :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨y,hy⟩ := h
    have hr : x ∈ (repairDiagonal I 3 0).range := ⟨y,congrArg Subtype.val hy⟩
    have hno : ¬ repairableExponent 3 0 1 := by
      intro h
      have he := h.1.2
      norm_num at he
    have he := (repairDiagonal_range_iff I 3 0 x).mp hr ⟨1,by simp [I]⟩ hno
    exact one_ne_zero he
  · apply (gapH1 (w := 3) (by decide)).injective
    change gapH1 (by decide : 0 < 3) (windowToLaurent (by decide) I 0
      (S.boundary.range.mkQ ⟨x,LinearMap.mem_ker.mpr rfl⟩)) = _
    rw [windowToLaurent_mk,map_zero]
    funext j
    rw [gap_apply]
    apply windowRow_off
    intro hj
    have he : gapExponent 3 j = 1 := by simpa [I] using hj
    have hge : (0:ℤ) ≤ (j.val : ℤ) := by positivity
    unfold gapExponent at he
    omega


end

end Incidence.ChartObstruction
