module

public import CRT.Representations.Sections.Atlas
public import CRT.Execution.Atlases.Dispatch
public import CRT.Examples.Complexity.Escape
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Incidence.AtlasExamples

open Set Polynomial AtlasDispatch
open scoped ENat

def domain (n : ℕ) : Set ℕ := {x | x ≤ n}

def pulse (n x : ℕ) : ℚ := if x = n then 1 else 0

def polynomialClass : WitnessClass ℕ ℚ where
  Template := Polynomial ℚ
  cost := natDegree
  realizes p D f := ∀ x ∈ D, p.eval (x : ℚ) = f x
  restrict h hr := fun x hx => hr x (h hx)
  congr he hr := fun x hx => (hr x hx).trans (he hx)

noncomputable def rootProduct (n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range n, (X - C (i : ℚ))

theorem rootProduct_eval (n x : ℕ) :
    (rootProduct n).eval (x : ℚ) = ∏ i ∈ Finset.range n, ((x : ℚ) - (i : ℚ)) := by
  simp [rootProduct, eval_prod]

theorem rootProduct_zero {n x : ℕ} (hx : x < n) : (rootProduct n).eval (x : ℚ) = 0 := by
  rw [rootProduct_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hx) (sub_self _)

theorem rootProduct_nonzero (n : ℕ) : (rootProduct n).eval (n : ℚ) ≠ 0 := by
  rw [rootProduct_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hi).ne' : (n : ℚ) ≠ (i : ℚ))

noncomputable def pulsePolynomial (n : ℕ) : Polynomial ℚ :=
  C ((rootProduct n).eval (n : ℚ))⁻¹ * rootProduct n

theorem pulsePolynomial_realizes (n : ℕ) :
    polynomialClass.realizes (pulsePolynomial n) (domain n) (pulse n) := by
  intro x hx
  change x ≤ n at hx
  by_cases h : x = n
  · subst x
    simp [pulsePolynomial, pulse, rootProduct_nonzero]
  · simp [pulsePolynomial, pulse, h, rootProduct_zero (lt_of_le_of_ne hx h)]

theorem rootProduct_degree (n : ℕ) : (rootProduct n).natDegree = n := by
  unfold rootProduct
  rw [natDegree_prod_of_monic (Finset.range n) _ (fun i _ => monic_X_sub_C (i : ℚ))]
  simp only [natDegree_X_sub_C]
  simp

theorem pulsePolynomial_degree_le (n : ℕ) : (pulsePolynomial n).natDegree ≤ n :=
  (natDegree_mul_le ..).trans (by simp [rootProduct_degree])

theorem polynomial_lower {n : ℕ} {p : Polynomial ℚ}
    (h : polynomialClass.realizes p (domain n) (pulse n)) : n ≤ p.natDegree := by
  have hp : p ≠ 0 := by
    intro he
    have hz := h n (show n ≤ n from le_rfl)
    simp [he, pulse] at hz
  let cast : ℕ ↪ ℚ := ⟨fun i => i, fun i j h => by
    change (i : ℚ) = (j : ℚ) at h
    exact_mod_cast h⟩
  let roots := (Finset.range n).map cast
  have hr : roots.val ⊆ p.roots := by
    intro x hx
    have hm : x ∈ roots := hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
    have hlt : i < n := Finset.mem_range.mp hi
    exact (mem_roots hp).mpr (by
      change p.eval (i : ℚ) = 0
      simpa [pulse, hlt.ne] using h i (show i ≤ n from hlt.le))
  simpa [roots] using card_le_degree_of_subset_roots hr

theorem single_budget (n k : ℕ) : polynomialClass.Within (domain n) (pulse n) k ↔ n ≤ k := by
  constructor
  · rintro ⟨p, hp, hb⟩
    exact (polynomial_lower hp).trans hb
  · exact fun h => ⟨pulsePolynomial n, pulsePolynomial_realizes n,
      (pulsePolynomial_degree_le n).trans h⟩

theorem single_minimum (n : ℕ) : polynomialClass.intrinsic (domain n) (pulse n) = n := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro k
  exact polynomialClass.intrinsic_le_iff.trans ((single_budget n k).trans
    (ENat.natCast_le_natCast).symm)

def pulsePatch (n : ℕ) (j : Fin 2) : Set ℕ := if j = 0 then {x | x < n} else {n}

noncomputable def pulseAtlas (n : ℕ) : polynomialClass.Atlas (Fin 2) (domain n) (pulse n) where
  patch := pulsePatch n
  subset j := by
    fin_cases j
    · exact fun _ hx => (show _ < n from hx).le
    · intro x hx
      exact (show x = n from hx).le
  cover x hx := by
    rcases lt_or_eq_of_le (show x ≤ n from hx) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  template j := if j = 0 then (0 : Polynomial ℚ) else (1 : Polynomial ℚ)
  realizes j := by
    fin_cases j
    · intro x hx
      change (0 : Polynomial ℚ).eval (x : ℚ) = pulse n x
      simp [pulse, (show x < n from hx).ne]
    · intro x hx
      change (1 : Polynomial ℚ).eval (x : ℚ) = pulse n x
      simp [pulse, show x = n from hx]

theorem pulse_maxChart (n : ℕ) : (pulseAtlas n).maxChart = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply ((pulseAtlas n).maxChart_le_iff 0).mpr
  intro j
  fin_cases j <;> simp [pulseAtlas, polynomialClass]

theorem finite_budget (n k : ℕ) : polynomialClass.FiniteOpenAtlasWithin (domain n) (pulse n) k :=
  ⟨2, pulseAtlas n, fun j => isOpen_discrete ((pulseAtlas n).patch j),
    (pulse_maxChart n).symm ▸ Nat.zero_le k⟩

theorem finite_minimum (n : ℕ) : polynomialClass.finiteOpenAtlasCost (domain n) (pulse n) = 0 :=
  le_antisymm ((polynomialClass.finiteOpenAtlasCost_le_iff 0).mpr (finite_budget n 0)) bot_le

theorem local_minimum (n : ℕ) : polynomialClass.localCost (domain n) (pulse n) = 0 :=
  le_antisymm (polynomialClass.finiteOpenAtlasWithin_localCost 0 (finite_budget n 0)) bot_le

def below (n : ℕ) : Chart ℕ ℚ := ⟨fun x => decide (x < n), fun _ => 0, 1, 1, 1, 1⟩

def endpoint (n : ℕ) : Chart ℕ ℚ := ⟨fun x => decide (x = n), fun _ => 1, 1, 1, 1, 1⟩

def charts (n : ℕ) : List (Chart ℕ ℚ) := [below n, endpoint n]

theorem charts_test_patch (n x : ℕ) :
    ((below n).test x = true ↔ x ∈ (pulseAtlas n).patch 0) ∧
    ((endpoint n).test x = true ↔ x ∈ (pulseAtlas n).patch 1) := by
  simp [below, endpoint, pulseAtlas, pulsePatch]

theorem charts_eval_template (n x : ℕ) :
    (below n).eval x = ((pulseAtlas n).template 0 : Polynomial ℚ).eval (x : ℚ) ∧
    (endpoint n).eval x = ((pulseAtlas n).template 1 : Polynomial ℚ).eval (x : ℚ) := by
  simp [pulseAtlas, below, endpoint]

theorem charts_implement (n : ℕ) : Implements (charts n) (domain n) (pulse n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_eq_of_le (show x ≤ n from hx) with h | h
    · exact ⟨below n, by simp [charts], by simp [below, h]⟩
    · exact ⟨endpoint n, by simp [charts], by simp [endpoint, h]⟩
  · intro c hc x ht
    simp only [charts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (of_decide_eq_true ht).le
    · exact (of_decide_eq_true ht : x = n).le
  · intro c hc x ht
    simp only [charts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp [below, pulse, (of_decide_eq_true ht : x < n).ne]
    · simp [endpoint, pulse, (of_decide_eq_true ht : x = n)]

theorem endpoint_charge (n : ℕ) : cost (dispatch n (charts n)) = 3 := by
  simp [charts, below, endpoint, dispatch, cost, Event.charge]

theorem charts_worst (n x : ℕ) : cost (dispatch x (charts n)) ≤ 3 :=
  cost_le_worstCharge x (charts n)

theorem enriched_budget (n : ℕ) : (dispatcherClass ℕ ℚ).Within (domain n) (pulse n) 3 :=
  (charts_implement n).within

theorem charts_storage (n : ℕ) : storage 1 1 (charts n) = ⟨2, 2, 1, 1⟩ := rfl

/-- A rejected test still consumes one step and one stored instruction in this tariff. -/
def reject : Chart ℕ ℚ := ⟨fun _ => false, fun _ => 0, 1, 1, 1, 1⟩

theorem padded_dispatch (m n : ℕ) :
    cost (dispatch n (List.replicate m reject ++ charts n)) = m + 3 := by
  rw [show charts n = [below n] ++ [endpoint n] from rfl, ← List.append_assoc]
  rw [dispatch_hit_cost]
  · simp [reject, below, endpoint, Nat.add_assoc]
  · intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · rw [(List.eq_of_mem_replicate hc)]
      rfl
    · simp [below]
  · simp [endpoint]

theorem padded_implements (m n : ℕ) :
    Implements (List.replicate m reject ++ charts n) (domain n) (pulse n) := by
  have h := charts_implement n
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, ht⟩ := h.covers x hx
    exact ⟨c, List.mem_append_right _ hc, ht⟩
  · intro c hc x ht
    rcases List.mem_append.mp hc with hc | hc
    · have he := List.eq_of_mem_replicate hc
      simp [he, reject] at ht
    · exact h.sound c hc x ht
  · intro c hc x ht
    rcases List.mem_append.mp hc with hc | hc
    · have he := List.eq_of_mem_replicate hc
      simp [he, reject] at ht
    · exact h.correct c hc x ht

theorem padded_storage (m n : ℕ) :
    storage 1 1 (List.replicate m reject ++ charts n) = ⟨m + 2, m + 2, 1, 1⟩ := by
  simp [storage, reject, charts, below, endpoint]

theorem reversed_endpoint (n : ℕ) :
    (dispatch n (charts n).reverse).1 = (dispatch n (charts n)).1 ∧
      cost (dispatch n (charts n).reverse) = 2 := by
  refine ⟨((charts_implement n).perm (List.reverse_perm _).symm).same_output
    (charts_implement n) n, ?_⟩
  simp [charts, below, endpoint, dispatch, cost, Event.charge]

theorem executable_control :
    dispatch 1 (charts 3) = (some 0, [.tested true 1, .evaluated 1]) ∧
    dispatch 3 (charts 3) = (some 1, [.tested false 1, .tested true 1, .evaluated 1]) ∧
    dispatch 4 (charts 3) = (none, [.tested false 1, .tested false 1]) := by decide

/-- Zero-charge finite supports make the failure of finite coverage independent
of both the chart budget and the output values. -/
def finiteSupportClass : WitnessClass ℕ Unit where
  Template := Finset ℕ
  cost _ := 0
  realizes t D _ := D ⊆ (t : Set ℕ)
  restrict h hr := h.trans hr
  congr _ hr := hr

theorem infinite_cover_gap :
    finiteSupportClass.localCost univ (fun _ => ()) = 0 ∧
    finiteSupportClass.finiteOpenAtlasCost univ (fun _ => ()) = ⊤ := by
  constructor
  · apply le_antisymm _ bot_le
    apply (finiteSupportClass.openAtlasWithin_iff_localCost 0).mp
    let a : finiteSupportClass.Atlas (↑(univ : Set ℕ)) univ (fun _ => ()) :=
      ⟨fun x => {x.val}, fun _ => subset_univ _, fun x hx => ⟨⟨x,hx⟩, rfl⟩,
       fun x => ({x.val} : Finset ℕ), fun _ => by simp [finiteSupportClass]⟩
    exact ⟨a, fun j => ⟨isOpen_discrete (a.patch j), le_rfl⟩⟩
  · apply finiteSupportClass.finiteOpenAtlasCost_eq_top_iff.mpr
    rintro ⟨_, n, a, _, _⟩
    classical
    let support := Finset.univ.biUnion a.template
    have hm (x : ℕ) : x ∈ support := by
      obtain ⟨j, hj⟩ := a.cover x (mem_univ x)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, a.realizes j hj⟩
    have he : (support : Set ℕ) = univ := eq_univ_of_forall hm
    exact Set.infinite_univ (he ▸ support.finite_toSet)

open CRT.Escape

def singleBudget (k : ℕ) : Set ℕ := {n | polynomialClass.Within (domain n) (pulse n) k}

def atlasBudget (k : ℕ) : Set ℕ :=
  {n | polynomialClass.FiniteOpenAtlasWithin (domain n) (pulse n) k}

def dispatchBudget (k : ℕ) : Set ℕ :=
  {n | Implements (charts n) (domain n) (pulse n) ∧
    ∀ x ∈ domain n, cost (dispatch x (charts n)) ≤ k}

def observeIndex (n : ℕ) : OnePoint ℕ := n

theorem single_tail (k : ℕ) : (singleBudget k)ᶜ = tail id k := by
  ext n
  exact not_congr (single_budget n k) |>.trans not_le

theorem atlas_budget_univ (k : ℕ) : atlasBudget k = univ :=
  eq_univ_of_forall fun n => finite_budget n k

theorem dispatch_budget_iff (n k : ℕ) : n ∈ dispatchBudget k ↔ 3 ≤ k :=
  ⟨fun h => by simpa only [endpoint_charge] using h.2 n (show n ≤ n from le_rfl),
    fun h => ⟨charts_implement n, fun x _ => (charts_worst n x).trans h⟩⟩

theorem escape_comparison :
    filtrationLocus observeIndex singleBudget = {OnePoint.infty} ∧
    filtrationLocus observeIndex atlasBudget = ∅ ∧
    filtrationLocus observeIndex dispatchBudget = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold observeIndex
    simpa only [filtrationLocus, single_tail, locus, closedTail] using Examples.nat_onePoint_escape
  · exact (filtrationLocus_eq_empty_iff_uniform_budget _ (fun _ _ _ _ _ => finite_budget _ _)).mpr
      ⟨0, atlas_budget_univ 0⟩
  · exact (filtrationLocus_eq_empty_iff_uniform_budget _ (fun k l h n hn =>
      (dispatch_budget_iff n l).mpr (((dispatch_budget_iff n k).mp hn).trans h))).mpr
      ⟨3, eq_univ_of_forall fun n => (dispatch_budget_iff n 3).mpr le_rfl⟩

/-- The same indexed tasks acquire escape when the supplied dispatcher is
padded by a growing rejected prefix. This measures a chosen implementation. -/
theorem padded_escape :
    filtrationLocus observeIndex (fun k =>
      {n | ∀ x ∈ domain n, cost (dispatch x (List.replicate n reject ++ charts n)) ≤ k}) =
      {OnePoint.infty} := by
  have he (n k : ℕ) :
      (∀ x ∈ domain n, cost (dispatch x (List.replicate n reject ++ charts n)) ≤ k) ↔ n + 3 ≤ k := by
    constructor
    · intro h
      simpa only [padded_dispatch] using h n (show n ≤ n from le_rfl)
    · intro h x _
      apply (cost_le_worstCharge x _).trans
      have hw (m : ℕ) : worstCharge (List.replicate m reject ++ charts n) = m + 3 := by
        induction m with
        | zero => rfl
        | succ m ih =>
          change 1 + max 1 (worstCharge (List.replicate m reject ++ charts n)) = m + 1 + 3
          rw [ih]
          omega
      exact (hw n).symm ▸ h
  have hs : (fun k => {n | ∀ x ∈ domain n,
      cost (dispatch x (List.replicate n reject ++ charts n)) ≤ k}) =
      (fun k => {n | n + 3 ≤ k}) := by
    funext k
    exact Set.ext fun n => he n k
  have hm : Monotone (fun k : ℕ => {n : ℕ | n + 3 ≤ k}) :=
    fun _ _ h _ hn => (show _ + 3 ≤ _ from hn).trans h
  rw [hs, ← filtrationLocus_reindex _ hm
    (u := fun k => k + 3) (fun k => ⟨k, by omega⟩)]
  have hb : ((fun k => {n : ℕ | n + 3 ≤ k}) ∘ (fun k => k + 3)) = singleBudget := by
    funext k
    ext n
    exact Nat.add_le_add_iff_right.trans (single_budget n k).symm
  rw [hb]
  exact escape_comparison.1

end Incidence.AtlasExamples
