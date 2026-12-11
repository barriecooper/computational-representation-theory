module

public import CRT.Algebraic.Geometry.Results.ActualChartDescent
public import CRT.Algebraic.Deformation.Lifting.BudgetedDescent
public import Mathlib.LinearAlgebra.Finsupp.Supported
meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.ChartObstruction

open Linearized TwoChart
open scoped ENat

noncomputable section

abbrev GapVector (w : ℕ) := Fin (w - 1) → ℂ

def insertGap (w : ℕ) : GapVector w →ₗ[ℂ] LaurentRow :=
  (Finsupp.lmapDomain ℂ ℂ (gapExponent w)).comp
    (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm.toLinearMap

@[simp] theorem gap_insertGap (w : ℕ) (g : GapVector w) : gap w (insertGap w g) = g := by
  funext i
  rw [gap_apply]
  change Finsupp.mapDomain (gapExponent w) ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm g)
    (gapExponent w i) = g i
  rw [Finsupp.mapDomain_apply_of_injective (gapExponent_injective w)]
  exact congrFun ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).apply_symm_apply g) i

/-- Actual polynomial chart states and a Laurent overlap. The target row
is inserted at the missing exponents on the left chart. -/
def weightedLaurent (w : ℕ) :
    TwoChart ℂ (GapVector w × Polynomial ℂ) (GapVector w × Polynomial ℂ)
      (GapVector w × LaurentRow) (GapVector w) (GapVector w) (GapVector w) where
  left := LinearMap.fst ℂ _ _
  right := LinearMap.fst ℂ _ _
  overlap := LinearMap.fst ℂ _ _
  stateLeft := (LinearMap.fst ℂ _ _).prod (insertGap w |>.coprod firstRow)
  stateRight := LinearMap.id.prodMap (secondRow w)
  targetLeft := LinearMap.id
  targetRight := LinearMap.id
  left_square := rfl
  right_square := rfl

def overlapRow (w : ℕ) : LinearMap.ker (weightedLaurent w).overlap ≃ₗ[ℂ] LaurentRow where
  toFun v := v.val.2
  invFun r := ⟨(0, r), rfl⟩
  left_inv v := Subtype.ext (Prod.ext (LinearMap.mem_ker.mp v.property).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowCorrections (w : ℕ) : (Polynomial ℂ × Polynomial ℂ) →ₗ[ℂ] (weightedLaurent w).Corrections :=
  LinearMap.prodMap
    (((0 : Polynomial ℂ →ₗ[ℂ] GapVector w).prod LinearMap.id).codRestrict _ fun _ => rfl)
    (((0 : Polynomial ℂ →ₗ[ℂ] GapVector w).prod LinearMap.id).codRestrict _ fun _ => rfl)

theorem rowCorrections_surjective (w : ℕ) : Function.Surjective (rowCorrections w) := by
  rintro ⟨a, b⟩
  refine ⟨(a.val.2, b.val.2), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact Prod.ext (LinearMap.mem_ker.mp a.property).symm rfl
  · exact Prod.ext (LinearMap.mem_ker.mp b.property).symm rfl

theorem rowCorrections_injective (w : ℕ) : Function.Injective (rowCorrections w) := by
  intro p q h
  exact congrArg (fun d : (weightedLaurent w).Corrections => (d.1.val.2, d.2.val.2)) h

theorem rowCorrections_square (w : ℕ) (p : Polynomial ℂ × Polynomial ℂ) :
    overlapRow w ((weightedLaurent w).kernelDifference (rowCorrections w p)) =
      rowDifference w p := by
  change insertGap w 0 + firstRow p.1 - secondRow w p.2 = _
  rw [map_zero, zero_add]
  rfl

theorem weighted_range_iff {w : ℕ} (hw : 0 < w)
    (v : LinearMap.ker (weightedLaurent w).overlap) :
    v ∈ LinearMap.range (weightedLaurent w).kernelDifference ↔ gap w (overlapRow w v) = 0 := by
  rw [← LinearMap.mem_ker, ← range_rowDifference hw]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨p, rfl⟩ := rowCorrections_surjective w d
    exact ⟨p, (rowCorrections_square w p).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨rowCorrections w p, (overlapRow w).injective ((rowCorrections_square w p).trans hp)⟩

def weightedGap (w : ℕ) : LinearMap.ker (weightedLaurent w).overlap →ₗ[ℂ] GapVector w :=
  (gap w).comp (overlapRow w).toLinearMap

theorem weightedGap_surjective (w : ℕ) : Function.Surjective (weightedGap w) :=
  (gap_surjective w).comp (overlapRow w).surjective

def weightedObstructionEquiv {w : ℕ} (hw : 0 < w) :=
  (weightedLaurent w).obstructionEquiv (weightedGap w)
    (SetLike.ext fun v => weighted_range_iff hw v)
    (weightedGap_surjective w)

def markedRows (w : ℕ) (g : GapVector w) (p : Polynomial ℂ × Polynomial ℂ) :
    (weightedLaurent w).LocalPairs :=
  ⟨((g, p.1), (g, p.2)), LinearMap.mem_ker.mpr (add_neg_cancel g)⟩

theorem markedRows_difference (w : ℕ) (g : GapVector w) (p : Polynomial ℂ × Polynomial ℂ) :
    overlapRow w ((weightedLaurent w).localDifference (markedRows w g p)) =
      insertGap w g + rowDifference w p := by
  change insertGap w g + firstRow p.1 + -secondRow w p.2 = _
  change insertGap w g + firstRow p.1 + -secondRow w p.2 =
    insertGap w g + (firstRow p.1 - secondRow w p.2)
  rw [sub_eq_add_neg, add_assoc]

theorem weighted_connecting {w : ℕ} (hw : 0 < w) (g : GapVector w)
    (p : Polynomial ℂ × Polynomial ℂ) :
    weightedObstructionEquiv hw ((weightedLaurent w).connecting
      ((weightedLaurent w).localTargets.rangeRestrict (markedRows w g p))) = g := by
  rw [weightedObstructionEquiv, obstructionEquiv_connecting]
  change gap w (overlapRow w ((weightedLaurent w).localDifference (markedRows w g p))) = g
  rw [markedRows_difference, map_add, gap_insertGap]
  have h := (LinearMap.mem_ker.mp ((range_rowDifference hw) ▸
    (LinearMap.mem_range_self (rowDifference w) p)))
  rw [h, add_zero]

theorem weighted_matching_iff {w : ℕ} (hw : 0 < w) (g : GapVector w)
    (p : Polynomial ℂ × Polynomial ℂ) :
    (weightedLaurent w).localTargets.rangeRestrict (markedRows w g p) ∈
      LinearMap.range (weightedLaurent w).matchingTargets ↔ g = 0 := by
  rw [range_matchingTargets, LinearMap.mem_ker, ← (weightedObstructionEquiv hw).map_eq_zero_iff,
    weighted_connecting hw]

/-- Permit polynomial degrees at most k in each chart, measured by the
corresponding window of the actual overlap row. This is a degree budget,
independent of the number of nonzero terms or arithmetic cost. -/
def rowWindow (w k : ℕ) : Submodule ℂ LaurentRow :=
  Finsupp.supported ℂ ℂ {i | -(w : ℤ) - k ≤ i ∧ i ≤ (k : ℤ)}

def laurentBudget (w k : ℕ) : Submodule ℂ (weightedLaurent w).Corrections :=
  (rowWindow w k).comap ((overlapRow w).toLinearMap.comp (weightedLaurent w).kernelDifference)

theorem laurentBudget_mono (w : ℕ) : Monotone (laurentBudget w) := by
  intro k l h d hd
  apply (Finsupp.supported_mono _ : rowWindow w k ≤ rowWindow w l) hd
  intro i hi
  change -(w : ℤ) - k ≤ i ∧ i ≤ (k : ℤ) at hi
  change -(w : ℤ) - l ≤ i ∧ i ≤ (l : ℤ)
  omega

theorem laurentBudget_exhaustive (w : ℕ) (d : (weightedLaurent w).Corrections) :
    ∃ k, d ∈ laurentBudget w k := by
  let r := overlapRow w ((weightedLaurent w).kernelDifference d)
  refine ⟨r.support.sup Int.natAbs, (Finsupp.mem_supported ℂ r).mpr ?_⟩
  intro i hi
  have hm : i.natAbs ≤ r.support.sup Int.natAbs := Finset.le_sup hi
  change -(w : ℤ) - (r.support.sup Int.natAbs : ℕ) ≤ i ∧ i ≤ (r.support.sup Int.natAbs : ℕ)
  omega

/-- The sharp budget test for any actual compatible local pair. -/
theorem laurent_cost_le_iff {w : ℕ} (hw : 0 < w)
    (x : (weightedLaurent w).LocalPairs) (k : ℕ) :
    (weightedLaurent w).correctionCost (laurentBudget w) x ≤ (k : ℕ∞) ↔
      gap w (overlapRow w ((weightedLaurent w).localDifference x)) = 0 ∧
        overlapRow w ((weightedLaurent w).localDifference x) ∈ rowWindow w k := by
  rw [correctionCost_le_iff _ (laurentBudget_mono w), correctable_iff_mem]
  constructor
  · rintro ⟨d, hd, he⟩
    exact ⟨(weighted_range_iff hw _).mp ⟨d, he⟩, he ▸ hd⟩
  · rintro ⟨hg, hwnd⟩
    obtain ⟨d, hd⟩ := (weighted_range_iff hw _).mpr hg
    refine ⟨d, ?_, hd⟩
    change overlapRow w ((weightedLaurent w).kernelDifference d) ∈ rowWindow w k
    rwa [hd]


/-- Because the two polynomial rows have disjoint supports, the overlap
window bounds both degrees separately. In particular cancellation cannot
hide an over-budget coefficient. -/
theorem rowDifference_mem_window_iff {w : ℕ} (hw : 0 < w) (k : ℕ)
    (p : Polynomial ℂ × Polynomial ℂ) :
    rowDifference w p ∈ rowWindow w k ↔
      (∀ n > k, p.1.coeff n = 0) ∧ (∀ n > k, p.2.coeff n = 0) := by
  rw [rowWindow, Finsupp.mem_supported']
  constructor
  · intro h
    constructor <;> intro n hn
    · have hz := h (n : ℤ) (by change ¬ (-(w : ℤ) - k ≤ n ∧ (n : ℤ) ≤ k); omega)
      rw [rowDifference_apply, firstRow_nat, secondRow_apply, firstRow_neg _ (by omega),
        sub_zero] at hz
      exact hz
    · have hz := h (-(w : ℤ) - n) (by
        change ¬ (-(w : ℤ) - k ≤ -(w : ℤ) - n ∧ -(w : ℤ) - n ≤ k)
        omega)
      rw [rowDifference_apply, firstRow_neg _ (by omega), secondRow_apply,
        show -(w : ℤ) - (-(w : ℤ) - n) = (n : ℤ) by omega, firstRow_nat, zero_sub] at hz
      exact neg_eq_zero.mp hz
  · rintro ⟨hl, hr⟩ i hi
    change ¬ (-(w : ℤ) - k ≤ i ∧ i ≤ (k : ℤ)) at hi
    rw [rowDifference_apply, secondRow_apply]
    by_cases hpos : 0 ≤ i
    · have hnk : k < i.toNat := by omega
      rw [firstRow_neg p.2 (by omega), sub_zero, ← Int.toNat_of_nonneg hpos, firstRow_nat]
      exact hl _ hnk
    · rw [firstRow_neg p.1 (by omega), zero_sub]
      by_cases hneg : 0 ≤ -(w : ℤ) - i
      · have hnk : k < (-(w : ℤ) - i).toNat := by omega
        rw [← Int.toNat_of_nonneg hneg, firstRow_nat, hr _ hnk, neg_zero]
      · rw [firstRow_neg _ (by omega), neg_zero]

theorem marked_cost_le_iff {w : ℕ} (hw : 0 < w) (g : GapVector w)
    (p : Polynomial ℂ × Polynomial ℂ) (k : ℕ) :
    (weightedLaurent w).correctionCost (laurentBudget w) (markedRows w g p) ≤ (k : ℕ∞) ↔
      g = 0 ∧ (∀ n > k, p.1.coeff n = 0) ∧ (∀ n > k, p.2.coeff n = 0) := by
  rw [laurent_cost_le_iff hw, markedRows_difference, map_add, gap_insertGap]
  have h : gap w (rowDifference w p) = 0 := LinearMap.mem_ker.mp
    ((range_rowDifference hw) ▸ LinearMap.mem_range_self (rowDifference w) p)
  rw [h, add_zero]
  constructor
  · rintro ⟨hg, hrow⟩
    refine ⟨hg, (rowDifference_mem_window_iff hw _ _).mp ?_⟩
    simpa only [hg, map_zero, zero_add] using hrow
  · rintro ⟨rfl, hp⟩
    exact ⟨rfl, by simpa only [map_zero, zero_add] using (rowDifference_mem_window_iff hw _ _).mpr hp⟩

theorem marked_cost_eq_top_iff {w : ℕ} (hw : 0 < w) (g : GapVector w)
    (p : Polynomial ℂ × Polynomial ℂ) :
    (weightedLaurent w).correctionCost (laurentBudget w) (markedRows w g p) = ⊤ ↔ g ≠ 0 := by
  rw [correctionCost_eq_top_iff, exists_correctable_iff_connecting_zero _ (laurentBudget_exhaustive w),
    ← (weightedObstructionEquiv hw).map_eq_zero_iff, weighted_connecting hw]

/-- With no missing coefficient the least budget is the larger of the two
actual polynomial degrees. The zero polynomial has natural degree zero. -/
theorem marked_zero_gap_cost {w : ℕ} (hw : 0 < w) (p : Polynomial ℂ × Polynomial ℂ) :
    (weightedLaurent w).correctionCost (laurentBudget w) (markedRows w 0 p) =
      (max p.1.natDegree p.2.natDegree : ℕ) := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  change _ ≤ (k : ℕ∞) ↔ ((max p.1.natDegree p.2.natDegree : ℕ) : ℕ∞) ≤ (k : ℕ∞)
  rw [marked_cost_le_iff hw, ENat.natCast_le_natCast, max_le_iff,
    Polynomial.natDegree_le_iff_coeff_eq_zero, Polynomial.natDegree_le_iff_coeff_eq_zero]
  simp

/-- A removable monomial mismatch costs exactly its degree. The zero target
also has the zero mark, which costs zero. -/
theorem monomial_mark_cost {w : ℕ} (hw : 0 < w) (n : ℕ) :
    (weightedLaurent w).correctionCost (laurentBudget w)
      (markedRows w 0 (Polynomial.monomial n 1, 0)) = (n : ℕ∞) ∧
    (weightedLaurent w).correctionCost (laurentBudget w) (markedRows w 0 (0, 0)) = 0 := by
  constructor
  · rw [marked_zero_gap_cost hw]
    simp
  · rw [marked_zero_gap_cost hw]
    simp

theorem gap_rowDifference {w : ℕ} (hw : 0 < w) (p : Polynomial ℂ × Polynomial ℂ) :
    gap w (rowDifference w p) = 0 :=
  LinearMap.mem_ker.mp ((range_rowDifference hw) ▸ LinearMap.mem_range_self (rowDifference w) p)

/-- Act on the missing exponents by P and retain both genuine polynomial
rows. This acts on the whole Laurent overlap, not just its quotient. -/
def projectOverlapRow (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) : LaurentRow →ₗ[ℂ] LaurentRow :=
  LinearMap.id - (insertGap w).comp (gap w) + (insertGap w).comp (P.comp (gap w))

theorem projectOverlapRow_gap (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) (r : LaurentRow) :
    gap w (projectOverlapRow w P r) = P (gap w r) := by
  change gap w (r - insertGap w (gap w r) + insertGap w (P (gap w r))) = _
  rw [map_add, map_sub, gap_insertGap, gap_insertGap, sub_self, zero_add]

theorem projectOverlapRow_fixed {w : ℕ} (P : GapVector w →ₗ[ℂ] GapVector w)
    {r : LaurentRow} (h : gap w r = 0) : projectOverlapRow w P r = r := by
  change r - insertGap w (gap w r) + insertGap w (P (gap w r)) = r
  simp only [h, map_zero, sub_zero, add_zero]

theorem projectOverlapRow_insert (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) (g : GapVector w) :
    projectOverlapRow w P (insertGap w g) = insertGap w (P g) := by
  change insertGap w g - insertGap w (gap w (insertGap w g)) +
    insertGap w (P (gap w (insertGap w g))) = _
  rw [gap_insertGap, sub_self, zero_add]

def projectChart (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) :
    (GapVector w × Polynomial ℂ) →ₗ[ℂ] (GapVector w × Polynomial ℂ) :=
  P.prodMap LinearMap.id

def projectOverlap (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) :
    (GapVector w × LaurentRow) →ₗ[ℂ] (GapVector w × LaurentRow) :=
  P.prodMap (projectOverlapRow w P)

/-- Commuting maps on the actual local and overlap states and targets. -/
theorem project_chart_squares {w : ℕ} (hw : 0 < w) (P : GapVector w →ₗ[ℂ] GapVector w) :
    let T := weightedLaurent w
    let a := projectChart w P
    let b := projectOverlap w P
    T.left.comp a = P.comp T.left ∧ T.right.comp a = P.comp T.right ∧
      T.overlap.comp b = P.comp T.overlap ∧
      b.comp T.stateLeft = T.stateLeft.comp a ∧ b.comp T.stateRight = T.stateRight.comp a := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · apply LinearMap.ext
    rintro ⟨g, p⟩
    apply Prod.ext
    · rfl
    · change projectOverlapRow w P (insertGap w g + firstRow p) =
        insertGap w (P g) + firstRow p
      have h : gap w (firstRow p) = 0 := by
        simpa [rowDifference] using gap_rowDifference hw (p, 0)
      rw [map_add, projectOverlapRow_insert, projectOverlapRow_fixed _ h]
  · apply LinearMap.ext
    rintro ⟨g, p⟩
    apply Prod.ext
    · rfl
    · change projectOverlapRow w P (secondRow w p) = secondRow w p
      apply projectOverlapRow_fixed
      simpa [rowDifference] using gap_rowDifference hw (0, p)

def projectLocalPairs (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) :
    (weightedLaurent w).LocalPairs →ₗ[ℂ] (weightedLaurent w).LocalPairs :=
  (((projectChart w P).prodMap (projectChart w P)).comp
    (weightedLaurent w).LocalPairs.subtype).codRestrict _ fun x => by
    have hx := LinearMap.mem_ker.mp x.property
    change x.val.1.1 + -x.val.2.1 = 0 at hx
    apply LinearMap.mem_ker.mpr
    change P x.val.1.1 + -P x.val.2.1 = 0
    rw [← map_neg, ← map_add, hx, map_zero]

theorem projectLocalPairs_difference {w : ℕ} (hw : 0 < w) (P : GapVector w →ₗ[ℂ] GapVector w)
    (x : (weightedLaurent w).LocalPairs) :
    overlapRow w ((weightedLaurent w).localDifference (projectLocalPairs w P x)) =
      projectOverlapRow w P (overlapRow w ((weightedLaurent w).localDifference x)) := by
  have ⟨_, _, _, hl, hr⟩ := project_chart_squares hw P
  have he := congrArg Prod.snd (LinearMap.congr_fun hl x.val.1)
  have hf := congrArg Prod.snd (LinearMap.congr_fun hr x.val.2)
  change projectOverlapRow w P (insertGap w x.val.1.1 + firstRow x.val.1.2) =
      insertGap w (P x.val.1.1) + firstRow x.val.1.2 at he
  change projectOverlapRow w P (secondRow w x.val.2.2) = secondRow w x.val.2.2 at hf
  change insertGap w (P x.val.1.1) + firstRow x.val.1.2 + -secondRow w x.val.2.2 =
    projectOverlapRow w P (insertGap w x.val.1.1 + firstRow x.val.1.2 + -secondRow w x.val.2.2)
  rw [map_add, map_neg, he, hf]

theorem project_kernelDifference_fixed {w : ℕ} (hw : 0 < w)
    (P : GapVector w →ₗ[ℂ] GapVector w) (d : (weightedLaurent w).Corrections) :
    projectOverlapRow w P (overlapRow w ((weightedLaurent w).kernelDifference d)) =
      overlapRow w ((weightedLaurent w).kernelDifference d) :=
  projectOverlapRow_fixed P ((weighted_range_iff hw _).mp (LinearMap.mem_range_self _ _))

/-- Transport between the budget quotients, using the actual overlap map.
All allowed correction rows are fixed, at every budget. -/
def projectOverlapKernel (w : ℕ) (P : GapVector w →ₗ[ℂ] GapVector w) :=
  (overlapRow w).symm.toLinearMap.comp
    ((projectOverlapRow w P).comp (overlapRow w).toLinearMap)

def projectBudgetClass {w : ℕ} (hw : 0 < w) (P : GapVector w →ₗ[ℂ] GapVector w) (k : ℕ) :=
  (weightedLaurent w).budgetOverlapEnd (laurentBudget w k) (projectOverlapKernel w P) (fun d => by
    change (overlapRow w).symm (projectOverlapRow w P
      (overlapRow w ((weightedLaurent w).kernelDifference d))) = _
    rw [project_kernelDifference_fixed hw, LinearEquiv.symm_apply_apply])

theorem projectBudgetClass_commutes {w : ℕ} (hw : 0 < w)
    (P : GapVector w →ₗ[ℂ] GapVector w) (k : ℕ) (x : (weightedLaurent w).LocalPairs) :
    projectBudgetClass hw P k ((weightedLaurent w).budgetClass (laurentBudget w k) x) =
      (weightedLaurent w).budgetClass (laurentBudget w k) (projectLocalPairs w P x) := by
  have h : projectOverlapKernel w P ((weightedLaurent w).localDifference x) =
      (weightedLaurent w).localDifference (projectLocalPairs w P x) := by
    apply (overlapRow w).injective
    change overlapRow w ((overlapRow w).symm (projectOverlapRow w P
      (overlapRow w ((weightedLaurent w).localDifference x)))) = _
    rw [LinearEquiv.apply_symm_apply, projectLocalPairs_difference hw]
  unfold projectBudgetClass
  rw [budgetOverlapEnd_apply, h]
  rfl

theorem projectBudgetClass_transition {w : ℕ} (hw : 0 < w)
    (P : GapVector w →ₗ[ℂ] GapVector w) {k l : ℕ} (h : k ≤ l) :
    ((weightedLaurent w).budgetTransition (laurentBudget_mono w h)).comp (projectBudgetClass hw P k) =
      (projectBudgetClass hw P l).comp ((weightedLaurent w).budgetTransition (laurentBudget_mono w h)) :=
  budgetOverlapEnd_transition _ (laurentBudget_mono w h) (projectOverlapKernel w P) (fun d => by
    change (overlapRow w).symm (projectOverlapRow w P
      (overlapRow w ((weightedLaurent w).kernelDifference d))) = _
    rw [project_kernelDifference_fixed hw, LinearEquiv.symm_apply_apply])

def retainFirstGap : GapVector 3 →ₗ[ℂ] GapVector 3 :=
  (LinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).comp (LinearMap.proj 0)

theorem retainFirstGap_effect :
    retainFirstGap (Pi.single (0 : Fin 2) 1) = Pi.single (0 : Fin 2) 1 ∧
    retainFirstGap (Pi.single (1 : Fin 2) 1) = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [retainFirstGap]

/-- Actual weight-three restriction maps retain the exponent -1 obstruction
and kill the exponent -2 obstruction. Their effect follows on the actual
connecting map of the transported local states. -/
theorem projected_connecting (g : GapVector 3) (p : Polynomial ℂ × Polynomial ℂ) :
    weightedObstructionEquiv (w := 3) (by decide) ((weightedLaurent 3).connecting
      ((weightedLaurent 3).localTargets.rangeRestrict
        (projectLocalPairs 3 retainFirstGap (markedRows 3 g p)))) = retainFirstGap g := by
  have he : projectLocalPairs 3 retainFirstGap (markedRows 3 g p) =
      markedRows 3 (retainFirstGap g) p := by apply Subtype.ext; rfl
  rw [he, weighted_connecting]


theorem projected_correctable {w : ℕ} (hw : 0 < w) (P : GapVector w →ₗ[ℂ] GapVector w)
    (k : ℕ) (x : (weightedLaurent w).LocalPairs)
    (h : (weightedLaurent w).Correctable (laurentBudget w k) x) :
    (weightedLaurent w).Correctable (laurentBudget w k) (projectLocalPairs w P x) := by
  apply (correctable_iff_class_zero _ _ _).mpr
  rw [← projectBudgetClass_commutes hw, (correctable_iff_class_zero _ _ _).mp h, map_zero]

theorem projected_cost_le {w : ℕ} (hw : 0 < w) (P : GapVector w →ₗ[ℂ] GapVector w)
    (x : (weightedLaurent w).LocalPairs) :
    (weightedLaurent w).correctionCost (laurentBudget w) (projectLocalPairs w P x) ≤
      (weightedLaurent w).correctionCost (laurentBudget w) x := by
  by_cases h : (weightedLaurent w).correctionCost (laurentBudget w) x = ⊤
  · rw [h]
    exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hk]
    apply (correctionCost_le_iff _ (laurentBudget_mono w) _ _).mpr
    exact projected_correctable hw P k x ((correctionCost_le_iff _ (laurentBudget_mono w) _ _).mp hk.ge)

theorem projected_gap_cost_controls :
    let T := weightedLaurent 3
    let A := laurentBudget 3
    let v (i : Fin 2) := projectLocalPairs 3 retainFirstGap (markedRows 3 (Pi.single i 1) (0, 0))
    T.correctionCost A (v 0) = ⊤ ∧ T.correctionCost A (v 1) = 0 := by
  dsimp only
  have h (i : Fin 2) : projectLocalPairs 3 retainFirstGap (markedRows 3 (Pi.single i 1) (0, 0)) =
      markedRows 3 (retainFirstGap (Pi.single i 1)) (0, 0) := by apply Subtype.ext; rfl
  constructor
  · rw [h 0, retainFirstGap_effect.1, marked_cost_eq_top_iff (by decide)]
    intro he
    have hval := congrFun he (0 : Fin 2)
    simp at hval
  · apply le_antisymm _ bot_le
    change _ ≤ ((0 : ℕ) : ℕ∞)
    rw [h 1, retainFirstGap_effect.2, marked_cost_le_iff (by decide)]
    simp


end

end Incidence.ChartObstruction
