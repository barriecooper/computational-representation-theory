module

public import CRT.Execution.Observers.StickyProjection

/-! # Per-fibre accounting for the reverse simulation -/

@[expose] public section

namespace Incidence.RootedPorts.Replay
variable {V W : Type} [DecidableEq V] [DecidableEq W] {P : RootedPorts V} {Q : RootedPorts W}
  (f : P.Substitution Q) (s : Finset V)

/-- Expand each coarse compute into a batch of all selected copies. The
peak includes the whole new batch before the previous values are freed. -/
def bulk : Finset W → Plan W → ℕ × ℕ
  | _, [] => (0,0)
  | r, (w,c)::us =>
    let rest := bulk c us
    ((fibre f s w).card + rest.1,max (spread f s (insert w r)).card rest.2)

variable {s} {r t : Finset W} {u : Plan W} {b : ℕ}

theorem bulk_run (cl : P.Closed s)
    (h : valid Q (s.image f.vertex) r u t = true) (bound : (bulk f s r u).2 ≤ b) :
    Run P s b (spread f s r) (spread f s t) (bulk f s r u).1 := by
  induction u generalizing r with
  | nil =>
    rw [valid,decide_eq_true_eq] at h
    subst t
    exact .start _
  | cons x xs ih =>
    obtain ⟨w,c⟩ := x
    simp only [bulk,max_le_iff] at bound ⊢
    rw [valid,Bool.and_eq_true] at h
    obtain ⟨_,fresh,inputs,sub,keep⟩ := of_decide_eq_true h.1
    have allocation : Run P s b (spread f s r) (spread f s (insert w r)) (fibre f s w).card := by
      rw [show spread f s (insert w r) = fibre f s w ∪ spread f s r by
        simp [spread]] at bound ⊢
      rw [← Nat.zero_add (fibre f s w).card]
      refine batch (.start _) _ (Finset.filter_subset _ _) ?_ ?_ bound.1
      · intro v hv hv'
        exact fresh ((Finset.mem_filter.mp hv).2 ▸ ((mem_spread f r v).mp hv').2)
      intro v hv i
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hv
      rw [mem_spread,← f.operand]
      exact ⟨cl.2 _ m i,by subst w; exact inputs _⟩
    refine (allocation.drop (d := spread f s c) ?_ ?_).append (ih h.2 bound.2)
    · intro v hv
      rw [mem_spread] at hv ⊢
      exact ⟨hv.1,sub hv.2⟩
    intro j hj
    rw [mem_spread,← f.output] at hj ⊢
    exact ⟨hj.1,keep _ hj.2⟩

theorem bulk_plan (cl : P.Closed s)
    (ok : valid Q (s.image f.vertex) ∅ u (outs Q) = true) :
    ∃ vs, valid P s ∅ vs (outs P) = true ∧ high ∅ vs ≤ (bulk f s ∅ u).2 ∧
      vs.length = (bulk f s ∅ u).1 := by
  have h := bulk_run f cl ok le_rfl
  rw [show spread f s ∅ = ∅ by simp [spread]] at h
  apply group _ rfl
  apply h.drop
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [mem_spread,← f.output]
    exact ⟨cl.1 j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  exact fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)

end Incidence.RootedPorts.Replay
