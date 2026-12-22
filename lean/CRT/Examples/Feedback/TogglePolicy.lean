module

public import CRT.Examples.Feedback.ToggleMonitor

/-!
# Compiling tagged policies at the shared-prefix quantifier

`compile` extends a compatible prefix to the designated stream and
transfers its actual first tag. `restore` builds the expanded assignments
from monitor traces. Neither direction assumes the root wins forever.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Monitor
open State Switching TimeExpansion Slice.Request
variable {w v : ℕ → Bool} {n : ℕ} {d e : Bool} {s : Bank}

/-- The monitored cost counts issued instructions plus every bank. -/
theorem charge (w : ℕ → Bool) (s : Bank) (d : Bool) (n : ℕ) :
    spent (runFixed w s d) n = 1 + 2*n + loss d (observed w n) := by
  rw [spent_eq,fixed_accounting]
  have h : (observed w n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [observed,ih]
  rw [h]

/-- Complete monitored assignments satisfy the original licence,
including the empty prefix, even on streams outside the test pair. -/
theorem licensed {t : State} (h : Trace w d n t) (s : Bank) :
    licence s w n (window (runFixed w s d) n) := by
  refine ⟨d,rfl,?_⟩
  rintro b rfl i l
  rw [charge]
  exact Nat.add_le_add_left ((sound h).2 i l b (fun _ _ => rfl)) _

/-- Restore the bank from the input history and initial state alone. -/
theorem bank_eq (s : Bank) (h : ∀ i < n, w i = v i) : banks w s n = banks v s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [banks,banks,h n (by omega),ih (fun i l => h _ (by omega))]

/-- Agreement on the inputs and first commitment fixes the entire
expanded assignment. At zero ticks the commitment is immaterial. -/
theorem restored_eq (s : Bank) (h : ∀ i < n, w i = v i) (g : 0 < n → d = e) :
    (window (runFixed w s d) n).val = (window (runFixed v s e) n).val := by
  apply (toggleSlice.assignmentEquiv n taggedGate).injective
  apply Slice.Schedule.ext
  · funext a i j
    exact congrFun (congrFun (bank_eq (w := w) (v := v) (n := i.val) s
      (fun k l => h k (by omega))) a) j
  · funext i
    change (toggleSlice.toSchedule _).frame i = (toggleSlice.toSchedule _).frame i
    rw [frame_eq,frame_eq]
    change (taggedTick d (w i.val) (banks w s i.val)).val =
      (taggedTick e (v i.val) (banks v s i.val)).val
    rw [g (Nat.zero_lt_of_lt i.isLt),h i.val i.isLt,bank_eq (v := v) s (fun k l => h k (by omega))]

/-- The actual policy type of the merged licence. -/
abbrev Plans (s : Bank) (n : ℕ) := Policy (read := taggedReadouts) (start := s)
  (out := fun w => (request w s).output) (licence s) n

/-- At a shared nonempty prefix, equality of restricted assignments forces
the same installed default, regardless of future inputs. -/
theorem same_tag (p : Plans s n) (a : p.plan w = window (runFixed w s d) n)
    (b : p.plan v = window (runFixed v s e) n) (l : 0 < n) (h : w 0 = v 0) : d = e := by
  have u := p.share 1 l w v (by
    intro i hi
    have : i = 0 := by omega
    subst i; exact h)
  rw [a,b] at u
  exact congrArg (fun z => (z.occurrence () (0,())).2.2) u

/-- A compatible input prefix has exactly the designated finite word. -/
theorem observed_eq {b : Bool} (h : Agrees w n b) :
    observed w n = observed (stream 1 b) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [observed,observed,ih (fun j g => h j (by omega)),h i (by omega)]

/-- Prefix completion transfers a budget from the promised continuation
without assuming that this particular stream never deviates. -/
theorem compile (p : Plans s n) (a : p.plan w = window (runFixed w s d) n) :
    ∃ t, Trace w d n t := by
  apply trace_iff.mpr
  intro i l b h
  by_cases z : i = 0
  · subst i; simp [observed,loss]
  obtain ⟨e,g,c⟩ := p.legal (stream 1 b)
  have u := same_tag p a g (by omega) (h 0 (by omega))
  subst e
  have j := observed_eq h
  have y := c b rfl i l
  rw [charge] at y
  rw [j]; omega

/-- A first-input decision with a monitor trace on every continuation
constructs an actual shared policy, using no future bits to pick a tag. -/
def restore (s : Bank) (f : Bool → Bool)
    (h : ∀ w : ℕ → Bool, ∃ t, Trace w (f (w 0)) n t) : Plans s n where
  plan w := window (runFixed w s (f (w 0))) n
  legal w := by
    obtain ⟨_,g⟩ := h w
    exact licensed g s
  share m l u v e := by
    change (cut (P := request u s) l (window (runFixed u s (f (u 0))) n)).val =
      (cut (P := request v s) l (window (runFixed v s (f (v 0))) n)).val
    rw [compatible,compatible]
    exact restored_eq s e (fun g => congrArg f (e 0 g))

/-- Exact finite policy comparison. A zero-tick policy does not inspect
any input, and its restored assignment is independent of f. -/
theorem plans_iff (s : Bank) (n : ℕ) :
    Nonempty (Plans s n) ↔ ∃ f : Bool → Bool, ∀ w : ℕ → Bool,
      ∃ t, Trace w (f (w 0)) n t := by
  refine ⟨?_,fun ⟨f,g⟩ => ⟨restore s f g⟩⟩
  rintro ⟨p⟩
  cases n with
  | zero => exact ⟨id,fun _ => ⟨_,.nil⟩⟩
  | succ n =>
    let f := fun i => Classical.choose (p.legal (fun _ => i))
    refine ⟨f,fun w => ?_⟩
    obtain ⟨d,g,_⟩ := p.legal w
    have e : d = f (w 0) := same_tag p g
      (Classical.choose_spec (p.legal (fun _ => w 0))).1 (by omega) rfl
    rw [← e]
    exact compile p g

end Incidence.FeedbackControls.Monitor
