module

public import CRT.Algebraic.Affine.GraphPatch

meta import Mathlib.Tactic.FinCases

/-!
# Cycle and filled triangle examples for marked sections
-/

@[expose] public section

namespace Incidence.AffineGraph.Cycle

open Set Incidence.OverlapSections

/-- At least two vertices are needed for the loop-free cover interpretation. -/
theorem no_loop (n : ℕ) (hn : 0 < n) :
    ∀ e, (graph n).source e ≠ (graph n).target e := by
  intro e he
  have h := congrArg Fin.val he
  rcases e with i | ⟨⟩
  · change i.val = i.val + 1 at h
    omega
  · change n = 0 at h
    omega

theorem global_cycle_iff (n : ℕ) (hn : 0 < n) (r : Edges n ℝ) :
    (∃ u : Vertices n ℝ,
      ∃ s : (edgeSpan (Edge n) ℝ).On (⋃ v, (graph n).patch v), ∀ i,
        (edgeSpan (Edge n) ℝ).restrictOn (subset_iUnion (graph n).patch i) s =
          (graph n).markedSections r u i) ↔ total n r = 0 := by
  rw [(graph n).global_lifts_iff (no_loop n hn), range_delta, LinearMap.mem_ker]

theorem marked_cycle_residual (n : ℕ) (hn : 0 < n) (r : Edges n ℝ) (ε : ℝ) :
    (∃ u : Vertices n ℝ, ∀ e,
      ‖(((graph n).markedSections r u ((graph n).source e)).val ⟨e, Or.inl rfl⟩).2 -
        (((graph n).markedSections r u ((graph n).target e)).val ⟨e, Or.inr rfl⟩).2‖ ≤ ε) ↔
      ‖mean r‖ ≤ ε := by
  rw [← uniform_repair_iff]
  simp only [(graph n).source_target_mismatch (no_loop n hn)]
  rfl

/-- Each unfilled overlap is a single edge input. The three distinct
charts cover the three inputs, and the cyclic mismatch of the constant
unit marks is observable-compatible and cannot be internally corrected. -/
theorem triangle_obstruction :
    ((⋃ v, (graph 2).patch v) = (univ : Set (Edge 2))) ∧
    (graph 2).patch 0 ∩ (graph 2).patch 1 ∩ (graph 2).patch 2 = ∅ ∧
    ¬ ∃ u : Vertices 2 ℝ, ∃ s : (edgeSpan (Edge 2) ℝ).CoverFamily (graph 2).patch,
      s.val = (graph 2).markedSections (fun _ => 1) u := by
  refine ⟨(graph 2).patch_cover, (graph 2).no_distinct_triple 0 1 2
    (by decide) (by decide) (by decide), ?_⟩
  rintro ⟨u, s, hs⟩
  have h := ((graph 2).marked_matching (no_loop 2 (by decide)) _ u).mp ⟨s, hs⟩
  have hzero := total_delta 2 u
  rw [h, total_constant] at hzero
  norm_num at hzero

/-- The filled control has a single actual point in every patch, pair,
and triple. Edge orientation is 0→1→2→0, so the last input is 2→0. -/
def filledPatch (_ : Fin 3) : Set Unit := univ

def filledEdges (e : Edges 2 ℝ) : OverlapSections.Edges filledPatch ℝ :=
  fun i j _ =>
    if i = j then 0
    else if i = 0 then (if j = 1 then e (.inl 0) else -e (.inr ()))
    else if i = 1 then (if j = 2 then e (.inl 1) else -e (.inl 0))
    else if j = 0 then e (.inr ()) else -e (.inl 1)

theorem filled_cycle_actual (e : Cycle.Edges 2 ℝ) :
    triple (R := ℝ) filledPatch (filledEdges e) = 0 ↔ total 2 e = 0 := by
  constructor
  · intro h
    have hc := congrFun (congrFun (congrFun (congrFun h 0) 1) 2)
      ⟨(), ⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
    have he : e (.inl 0) + e (.inl 1) + e (.inr ()) = 0 := by
      change e (.inl 0) + e (.inl 1) - (-e (.inr ())) = 0 at hc
      simpa only [sub_neg_eq_add] using hc
    simpa [total, Fin.sum_univ_two] using he
  · intro h
    let u : Vertices 2 ℝ := potential 2 e
    have he := potential_exact 2 e h
    have ht : filledEdges e = difference (R := ℝ) filledPatch (fun i _ => -u i) := by
      have h₀ : u 1 - u 0 = e (.inl 0) := congrFun he (.inl 0)
      have h₁ : u 2 - u 1 = e (.inl 1) := congrFun he (.inl 1)
      have h₂ : u 0 - u 2 = e (.inr ()) := congrFun he (.inr ())
      funext i j x
      fin_cases i <;> fin_cases j <;>
        simp [filledEdges, difference, ← h₀, ← h₁, ← h₂] <;> abel
    rw [ht]
    exact LinearMap.congr_fun (triple_difference (R := ℝ) (V := ℝ) filledPatch) _

end Incidence.AffineGraph.Cycle
