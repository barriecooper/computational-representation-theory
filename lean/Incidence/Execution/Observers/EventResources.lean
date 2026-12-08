module

public import Incidence.Execution.Observers.EventObserver

@[expose] public section

namespace Incidence.Instrumentation

/-- A nonnegative weight per event in a caller-chosen unit. -/
abbrev weighted (weight : E → Nat) : EventObserver E :=
  ⟨Nat, 0, fun total e => total + weight e⟩

theorem weighted_fold (weight : E → Nat) (events : List E) (total : Nat) :
    events.foldl (weighted weight).observe total = total + (events.map weight).sum := by
  induction events generalizing total with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih]; simp [Nat.add_assoc]

theorem weighted_prefix_le (weight : E → Nat) (xs ys : List E) (total : Nat) :
    xs.foldl (weighted weight).observe total ≤
      (xs ++ ys).foldl (weighted weight).observe total := by
  rw [List.foldl_append, weighted_fold weight ys]
  exact Nat.le_add_right _ _

inductive Allocation where
  | alloc (amount : Nat)
  | release (amount : Nat)
  deriving Repr, DecidableEq

structure LiveUsage where
  current : Nat
  peak : Nat
  deriving Repr, DecidableEq

namespace LiveUsage

/-- Failure is absorbing and records an invalid release. Amounts are in one
abstract unit shared by all allocations, such as simultaneously retained rows. -/
def tick (state : Option LiveUsage) (event : Allocation) : Option LiveUsage := do
  let s ← state
  match event with
  | .alloc k => return ⟨s.current + k, max s.peak (s.current + k)⟩
  | .release k => if k ≤ s.current then some ⟨s.current - k, s.peak⟩ else none

def observer : EventObserver Allocation := ⟨Option LiveUsage, some ⟨0, 0⟩, tick⟩

theorem fold_failed (events : List Allocation) : events.foldl tick none = none := by
  induction events with
  | nil => rfl
  | cons e es ih => exact ih

theorem release_succeeds_iff (s : LiveUsage) (k : Nat) :
    (tick (some s) (.release k)).isSome = true ↔ k ≤ s.current := by
  by_cases h : k ≤ s.current <;> simp [tick, h]

theorem valid_prefix {initial final : LiveUsage} {xs ys : List Allocation}
    (h : (xs ++ ys).foldl tick (some initial) = some final) :
    ∃ state, xs.foldl tick (some initial) = some state := by
  rw [List.foldl_append] at h
  cases hx : xs.foldl tick (some initial) with
  | some state => exact ⟨state, rfl⟩
  | none => simp [hx, fold_failed] at h

theorem tick_invariant {s t : LiveUsage} {e : Allocation}
    (valid : s.current ≤ s.peak) (h : tick (some s) e = some t) :
    t.current ≤ t.peak ∧ s.peak ≤ t.peak := by
  cases e with
  | alloc k =>
    simp [tick] at h
    subst t
    exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩
  | release k =>
    by_cases hk : k ≤ s.current
    · simp [tick, hk] at h
      subst t
      exact ⟨Nat.le_trans (Nat.sub_le ..) valid, Nat.le_refl _⟩
    · simp [tick, hk] at h

theorem fold_invariant {s t : LiveUsage} (events : List Allocation)
    (valid : s.current ≤ s.peak) (h : events.foldl tick (some s) = some t) :
    t.current ≤ t.peak ∧ s.peak ≤ t.peak := by
  induction events generalizing s with
  | nil =>
    simp at h
    subst t
    exact ⟨valid, Nat.le_refl _⟩
  | cons e es ih =>
    rw [List.foldl_cons] at h
    cases hnext : tick (some s) e with
    | none => simp [hnext, fold_failed] at h
    | some next =>
      have hs := tick_invariant valid hnext
      have ht := ih hs.1 (by simpa only [hnext] using h)
      exact ⟨ht.1, Nat.le_trans hs.2 ht.2⟩

theorem peak_bounds_prefix {s mid t : LiveUsage} (xs ys : List Allocation)
    (valid : s.current ≤ s.peak) (hx : xs.foldl tick (some s) = some mid)
    (ht : (xs ++ ys).foldl tick (some s) = some t) : mid.current ≤ t.peak := by
  have hm := fold_invariant xs valid hx
  rw [List.foldl_append, hx] at ht
  exact Nat.le_trans hm.1 (fold_invariant ys hm.1 ht).2

/-- Each successful step either retains the prior peak or attains a new one. -/
theorem tick_peak {s t : LiveUsage} {e : Allocation}
    (h : tick (some s) e = some t) : t.peak = s.peak ∨ t.peak = t.current := by
  cases e with
  | alloc k =>
    simp [tick] at h
    subst t
    by_cases hp : s.current + k ≤ s.peak
    · exact Or.inl (Nat.max_eq_left hp)
    · exact Or.inr (Nat.max_eq_right (by omega))
  | release k =>
    by_cases hk : k ≤ s.current
    · simp [tick, hk] at h
      subst t
      exact Or.inl rfl
    · simp [tick, hk] at h

/-- The final peak is inherited from the incoming segment or attained at a prefix. -/
theorem peak_attained {s t : LiveUsage} (events : List Allocation)
    (h : events.foldl tick (some s) = some t) :
    t.peak = s.peak ∨ ∃ xs ys mid, events = xs ++ ys ∧
      xs.foldl tick (some s) = some mid ∧ t.peak = mid.current := by
  induction events generalizing s with
  | nil =>
    simp at h
    subst t
    exact Or.inl rfl
  | cons e es ih =>
    rw [List.foldl_cons] at h
    cases he : tick (some s) e with
    | none => simp [he, fold_failed] at h
    | some next =>
      rcases ih (by simpa only [he] using h) with hp | ⟨xs, ys, mid, eq, hx, attains⟩
      · rcases tick_peak he with inherited | attained
        · exact Or.inl (hp.trans inherited)
        · exact Or.inr ⟨[e], es, next, rfl, he, hp.trans attained⟩
      · exact Or.inr ⟨e :: xs, ys, mid, congrArg (e :: ·) eq,
          by simpa only [List.foldl_cons, he] using hx, attains⟩

/-- A owns 5, then B owns 2, then A releases all 5 before B allocates 4 more.
The joint peak is 7 while the individual peaks sum to 11. -/
example :
    ([.alloc 5, .alloc 2, .release 5, .alloc 4, .release 6] : List Allocation).foldl
      tick observer.initial = some ⟨0, 7⟩ ∧
    ([.alloc 5, .release 5] : List Allocation).foldl tick observer.initial = some ⟨0, 5⟩ ∧
    ([.alloc 2, .alloc 4, .release 6] : List Allocation).foldl tick observer.initial =
      some ⟨0, 6⟩ := by decide

example : ([.release 1, .alloc 4] : List Allocation).foldl tick observer.initial = none :=
  by decide

end LiveUsage
end Incidence.Instrumentation
