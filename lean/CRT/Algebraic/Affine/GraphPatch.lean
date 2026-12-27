module

public import CRT.Representations.Sections.OverlapCochains
public import CRT.Algebraic.Affine.CycleCorrection

/-!
# Marked sections on incident edge patches
Use global_lifts_iff to reduce simultaneous lifting on a loopless graph to a gradient.
-/

@[expose] public section

namespace Incidence.AffineGraph

open Set

variable {V E R : Type} [CommRing R] (G : Graph V E)

/-- Edges incident to a vertex, with parallel occurrences kept distinct. -/
def Graph.patch (v : V) : Set E := {e | G.source e = v ∨ G.target e = v}

/-- Every edge lies in its source patch. -/
theorem Graph.patch_cover : (⋃ v, G.patch v) = univ := by
  apply eq_univ_of_forall
  intro e
  exact mem_iUnion.mpr ⟨G.source e, Or.inl rfl⟩

/-- Three distinct vertex patches have empty intersection. -/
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

/-- Forget the internal values of the marked sections. -/
def Graph.markedObservable [DecidableEq V] (r : E → R) (u : V → R) :
    (edgeSpan E R).ObservableFamily G.patch :=
  ⟨G.markedSections r u, fun _ _ _ _ _ => rfl⟩

/-- On a non-loop the mismatch is the mark minus the potential difference. -/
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

/-- On a loopless graph matching is precisely the gradient equation. -/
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

/-- A choice of potentials admits a global lift exactly when the marks form a gradient. -/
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
