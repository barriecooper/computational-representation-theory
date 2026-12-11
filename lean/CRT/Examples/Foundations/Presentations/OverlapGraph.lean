module

public import CRT.Representations.Sections.OverlapCochains
public import CRT.Algebraic.Affine.CycleCorrection
meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace Incidence.AffineGraph

open Set

variable {V E R : Type} [CommRing R] (G : Graph V E)

def Graph.patch (v : V) : Set E := {e | G.source e = v ∨ G.target e = v}

theorem Graph.patch_cover : (⋃ v, G.patch v) = univ := by
  apply eq_univ_of_forall
  intro e
  exact mem_iUnion.mpr ⟨G.source e, Or.inl rfl⟩

theorem Graph.no_distinct_triple (i j k : V) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    G.patch i ∩ G.patch j ∩ G.patch k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  rcases he with ⟨⟨hi, hj⟩, hk⟩
  change G.source e = i ∨ G.target e = i at hi
  change G.source e = j ∨ G.target e = j at hj
  change G.source e = k ∨ G.target e = k at hk
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk <;> aesop

/-- Keep the actual edge input and its local internal value. The observed
edge label does not reveal the internal value. -/
def edgeSpan (E R : Type) : BoundarySpan E E := ⟨E × R, Prod.fst, Prod.fst⟩

/-- At the outgoing endpoint the local state includes the supplied affine
offset. Changing a vertex potential shifts every state on that patch equally. -/
def Graph.markedSections [DecidableEq V] (r : E → R) (u : V → R) :
    ∀ v, (edgeSpan E R).On (G.patch v) :=
  fun v => ⟨fun e => (e.val, u v + (if G.source e.val = v then r e.val else 0)), rfl⟩

def Graph.markedObservable [DecidableEq V] (r : E → R) (u : V → R) :
    (edgeSpan E R).ObservableFamily G.patch :=
  ⟨G.markedSections r u, fun _ _ _ _ _ => rfl⟩

theorem Graph.source_target_mismatch [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (r : E → R) (u : V → R) (e : E) :
    ((G.markedSections r u (G.source e)).val ⟨e, Or.inl rfl⟩).2 -
      ((G.markedSections r u (G.target e)).val ⟨e, Or.inr rfl⟩).2 =
        r e - G.deltaOver u e := by
  change u (G.source e) + (if G.source e = G.source e then r e else 0) -
    (u (G.target e) + (if G.source e = G.target e then r e else 0)) =
      r e - (u (G.target e) - u (G.source e))
  rw [ite_eq_left rfl, ite_eq_right (noLoop e), add_zero]
  abel

theorem Graph.marked_matching [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (r : E → R) (u : V → R) :
    (∃ s : (edgeSpan E R).CoverFamily G.patch, s.val = G.markedSections r u) ↔
      G.deltaOver u = r := by
  constructor
  · rintro ⟨s, hs⟩
    funext e
    have h := s.property (G.source e) (G.target e) e (Or.inl rfl) (Or.inr rfl)
    rw [hs] at h
    have hx := G.source_target_mismatch noLoop r u e
    rw [congrArg Prod.snd h, sub_self] at hx
    exact sub_eq_zero.mp hx.symm |>.symm
  · intro h
    refine ⟨⟨G.markedSections r u, fun i j e hi hj => ?_⟩, rfl⟩
    change G.source e = i ∨ G.target e = i at hi
    change G.source e = j ∨ G.target e = j at hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · apply Prod.ext
      · rfl
      · apply sub_eq_zero.mp
        rw [G.source_target_mismatch noLoop r u e, h, sub_self]
    · symm
      apply Prod.ext
      · rfl
      · apply sub_eq_zero.mp
        rw [G.source_target_mismatch noLoop r u e, h, sub_self]
    · rfl

theorem Graph.global_lifts_iff [DecidableEq V] (noLoop : ∀ e, G.source e ≠ G.target e)
    (r : E → R) :
    (∃ u : V → R, ∃ s : (edgeSpan E R).On (⋃ v, G.patch v), ∀ i,
        (edgeSpan E R).restrictOn (subset_iUnion G.patch i) s = G.markedSections r u i) ↔
      r ∈ LinearMap.range (G.deltaOver (R := R)) := by
  constructor
  · rintro ⟨u, s, hs⟩
    refine ⟨u, (G.marked_matching noLoop r u).mp ?_⟩
    exact ⟨(edgeSpan E R).coverEquiv G.patch s, funext hs⟩
  · rintro ⟨u, hu⟩
    obtain ⟨f, hf⟩ := (G.marked_matching noLoop r u).mpr hu
    refine ⟨u, (edgeSpan E R).assemble G.patch f, fun i => ?_⟩
    rw [(edgeSpan E R).restrictOn_assemble G.patch f i, hf]

end Incidence.AffineGraph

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
