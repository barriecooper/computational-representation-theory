module

public import CRT.Algebraic.Observation.StoppedInnovation
public import CRT.Algebraic.Observation.Disagreement

/-! # Executed histories of the five-code readers

Keep the address and answer at every query. A prefix is padded by
leaving it unchanged after a leaf. Its length before padding counts
all reads, including repeated questions and queries of the error bit.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Tree
open Law.Stream
variable {I S : Type}

/-- The actual ordered queries and answers of one execution. -/
def logbook : Tree I → (I → Bool) → List (I × Bool)
  | .leaf _, _ => []
  | .ask i l r, x => (i,x i) :: (if x i then l.logbook x else r.logbook x)

/-- Executed query count before the final emission. -/
def count (t : Tree I) (x : I → Bool) := (t.logbook x).length

/-- The observable prefix, kept unchanged after stopping. -/
def history (t : Tree I) (k : ℕ) (x : I → Bool) := (t.logbook x).take k

/-- The tree depth bounds every realized duration. -/
theorem bounded (t : Tree I) (x : I → Bool) : t.count x ≤ t.depth := by
  unfold count
  induction t with
  | leaf => simp [logbook]
  | ask i l r hl hr =>
    cases h : x i <;> simp [logbook,h,depth] <;> omega

/-- The previous transcript is obtained by shortening the prefix. -/
theorem nested (t : Tree I) (k : ℕ) : Determines (t.history (k+1)) (t.history k) := by
  intro x y e
  simpa [history,List.take_take] using congrArg (List.take k) e

/-- A stopped prefix determines both the entire execution and the leaf. -/
theorem halt (t : Tree I) (k : ℕ) (x y : I → Bool) (h : t.count x ≤ k)
    (e : t.history k x = t.history k y) :
    t.logbook x = t.logbook y ∧ t.run x = t.run y := by
  unfold history at e
  unfold count at h
  induction t generalizing k with
  | leaf => simp [logbook,run]
  | ask i l r hl hr =>
    cases k with
    | zero => simp [logbook] at h
    | succ k =>
      cases a : x i <;> cases b : y i <;> simp [logbook,a,b] at e h
      · simpa [logbook,run,a,b] using hr k h e
      · simpa [logbook,run,a,b] using hl k h e

/-- The prefix decides whether the reader is still running. -/
theorem active (t : Tree I) (k : ℕ) :
    Determines (t.history k) (live t.count k) := by
  intro x y e
  unfold live
  split_ifs with a b b
  · rfl
  · have d : t.count y = t.count x := congrArg List.length (t.halt k y x (by omega) e.symm).1
    omega
  · have d : t.count x = t.count y := congrArg List.length (t.halt k x y (by omega) e).1
    omega
  · rfl

/-- The tariff is also a sum of expected predictable indicators. -/
theorem cost [Fintype S] (μ : Law S) (t : Tree I) (o : S → I → Bool) :
    μ.avg (fun s => (t.count (o s) : ℝ)) =
      ∑ k ∈ Finset.range t.depth, μ.avg (live (t.count ∘ o) k) :=
  duration μ _ _ fun s => t.bounded (o s)

/-- Addresses already paid for, forgetting repetitions. -/
def asked (t : Tree I) (k : ℕ) (x : I → Bool) :=
  (t.history k x).map Prod.fst

/-- Each recorded pair reports the true answer at its address. -/
theorem truthful (t : Tree I) (x : I → Bool) (i : I) (b : Bool)
    (h : (i,b) ∈ t.logbook x) : x i = b := by
  induction t with
  | leaf => simp [logbook] at h
  | ask j l r hl hr =>
    rw [logbook,List.mem_cons] at h
    rcases h with h|h
    · cases h; rfl
    split at h
    · exact hl h
    · exact hr h

/-- States with matching histories agree at every queried address. -/
theorem agree (t : Tree I) (k : ℕ) (x y : I → Bool)
    (e : t.history k x = t.history k y) (i : I) (h : i ∈ t.asked k x) : x i = y i := by
  obtain ⟨⟨j,b⟩,m,rfl⟩ := List.mem_map.mp h
  exact (t.truthful x j b (List.mem_of_mem_take m)).trans
    (t.truthful y j b (List.mem_of_mem_take (e ▸ m : (j,b) ∈ t.history k y))).symm

/-- Changing only unread coordinates preserves the complete prefix,
including its adaptive choices. -/
theorem replay (t : Tree I) (k : ℕ) (x y : I → Bool)
    (h : ∀ i ∈ t.asked k x, x i = y i) : t.history k x = t.history k y := by
  unfold asked history at *
  induction t generalizing k with
  | leaf => simp [logbook]
  | ask j l r hl hr =>
    cases k with
    | zero => simp
    | succ k =>
      have e := h j (by simp [logbook])
      cases a : x j <;> simp [logbook,a,← e] at h ⊢
      · exact hr k (by simpa using h)
      · exact hl k (by simpa using h)

end Incidence.Transcript.Parity.Tree
