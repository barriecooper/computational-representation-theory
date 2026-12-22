module

public import CRT.Examples.Feedback.TogglePolicy
meta import CRT.Examples.Feedback.CompositionControls
meta import CRT.Examples.Feedback.ToggleSafety
meta import CRT.Representations.Feedback.Safety

/-!
# From the safety computation to complete tagged service

`exact_depth` compares every finite game round to the actual Policy type.
`winning_run` executes the positional selector from a reachable viable
continuation and restores the corresponding frames and prices.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Monitor
open State Switching TimeExpansion Slice.Request
variable {w v : ℕ → Bool} {n k : ℕ} {d : Bool} {s t : State}

/-- Given the tag and current input, the concrete successor is forced. -/
theorem deterministic {i : Bool} (h : (d,t) ∈ row s i) : advance s i d = some t := by
  cases s <;> cases i <;> cases d <;> simp [row] at h <;> subst t <;> decide

/-- A fixed installation gives the same monitor state on identical prefixes. -/
theorem unique (a : Trace w d n s) (b : Trace v d n t) (h : ∀ j < n, w j = v j) :
    s = t := by
  induction a generalizing t with
  | nil => cases b; rfl
  | @snoc m x y a e ih =>
    cases b with
    | snoc g f =>
      have u := ih g (fun j l => h j (by omega))
      subst x
      rw [h m (by omega)] at e
      exact Option.some.inj ((deterministic e).symm.trans (deterministic f))

/-- A later trace contains a trace at every earlier horizon. -/
theorem truncate (a : Trace w d n s) (h : k ≤ n) : ∃ t, Trace w d k t := by
  induction a with
  | nil =>
    have : k = 0 := by omega
    subst k; exact ⟨_,.nil⟩
  | snoc g e ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | l
    · exact ⟨_,.snoc g e⟩
    · exact ih (Nat.le_of_lt_succ l)

/-- A common first decision with legal continuations survives the
remaining rounds. Change the next input while preserving the past. -/
theorem residual (f : Bool → Bool) (h : ∀ u : ℕ → Bool, ∃ y, Trace u (f (u 0)) n y)
    (m : ℕ) (l : k+m = n) (a : Trace w (f (w 0)) k s) : s ∈ full.live m := by
  induction m generalizing w k s with
  | zero => exact full.covers _
  | succ m ih =>
    apply (full.succ _ _).mpr
    intro i
    let u (j : ℕ) := if j < k then w j else i
    obtain ⟨_,g⟩ := h u
    obtain ⟨y,b⟩ := truncate g (show k+1 ≤ n by omega)
    cases b with
    | @snoc _ x _ c e =>
      have eq : s = x := by
        cases k with
        | zero => cases a; cases c; rfl
        | succ k =>
          have g : u 0 = w 0 := by simp [u]
          rw [g] at c
          exact unique a c (fun j hj => by simp only [u,ite_eq_left hj])
      subst x
      have ui : u k = i := by simp [u]
      exact ⟨(f (u 0),y),ui ▸ e,ih (k := k+1) (w := u) (by omega) (.snoc c e)⟩

/-- Once installed, every available response keeps the original tag. -/
theorem preserves {i b : Bool} (a : lock s = some d) (g : (b,t) ∈ row s i) :
    b = d ∧ lock t = some d := by
  obtain ⟨e,h,_⟩ := update _ _ _ _ g
  rw [a] at h
  have u : d = b := Option.some.inj (h.resolve_left (by simp))
  exact ⟨u.symm,u.symm ▸ e⟩

/-- Extend using the selected responses into successively shorter regions. -/
theorem finish (m : ℕ) (h : s ∈ full.live m) (a : Trace w d k s)
    (e : lock s = some d) : ∃ t, Trace w d (k+m) t := by
  induction m generalizing k s with
  | zero => exact ⟨_,a⟩
  | succ m ih =>
    obtain ⟨⟨b,t⟩,g,_,u⟩ := full.picked (W := full.live m) h (w k)
    obtain ⟨rfl,j⟩ := preserves e g
    rw [show k+(m+1) = k+1+m by omega]
    exact ih u (.snoc a g) j

/-- Read the actual first response. The fallback is unreachable under
positive-depth survival. At depth zero no commitment is needed. -/
def first (m : ℕ) (i : Bool) :=
  ((full.pick (full.live m) State.start i).getD (false,State.start)).1

/-- Every computed round agrees with complete licensed policy feasibility. -/
theorem exact_depth (b : Bank) (n : ℕ) :
    State.start ∈ full.live n ↔ Nonempty (Plans b n) := by
  rw [plans_iff]
  constructor
  · intro h
    cases n with
    | zero => exact ⟨id,fun _ => ⟨_,.nil⟩⟩
    | succ m =>
      refine ⟨first m,fun w => ?_⟩
      obtain ⟨⟨d,t⟩,g,e,u⟩ := full.picked (W := full.live m) h (w 0)
      have j : first m (w 0) = d := by simp [first,e]
      rw [j,show m+1 = 1+m by omega]
      exact finish m u (.snoc .nil g) (update _ _ _ _ g).1
  · rintro ⟨f,h⟩
    exact residual (w := fun _ => false) f h n (Nat.zero_add n) .nil

/-- State reached after m further selected moves starting at time k.
No legal response is invented at a dead end. -/
def follow (w : ℕ → Bool) (k : ℕ) (s : State) : ℕ → Option State
  | 0 => some s
  | m+1 => (follow w k s m).bind fun x =>
      (full.pick full.win x (w (k+m))).map Prod.snd

/-- Decorate the computed action with all occurrence and wire values. -/
def respond (x : State) (i : Bool) (b : Bank) :=
  (full.pick full.win x i).map fun r => (r.2,(taggedTick r.1 i b).val)

/-- On an installed winning continuation, actual selected actions keep
the tag. The independently updated bank supplies the full next frame. -/
theorem winning_run (b : Bank) (a : Trace w d k s) (h : s ∈ full.win)
    (e : lock s = some d) (m : ℕ) :
    ∃ x y, follow w k s m = some x ∧ x ∈ full.win ∧
      Trace w d (k+m) x ∧ lock x = some d ∧
      respond x (w (k+m)) (banks w b (k+m)) = some (y,(runFixed w b d).frame (k+m)) ∧
      follow w k s (m+1) = some y := by
  have next {x : State} (u : x ∈ full.win) (j : lock x = some d) (i : Bool) :
      ∃ y, (d,y) ∈ row x i ∧ full.pick full.win x i = some (d,y) ∧
        y ∈ full.win ∧ lock y = some d := by
    obtain ⟨⟨r,y⟩,g,v,f⟩ := full.selected u i
    obtain ⟨rfl,l⟩ := preserves j g
    exact ⟨_,g,v,f,l⟩
  have loop (n : ℕ) : ∃ x, follow w k s n = some x ∧
      x ∈ full.win ∧ Trace w d (k+n) x ∧ lock x = some d := by
    induction n with
    | zero => exact ⟨s,rfl,h,a,e⟩
    | succ n ih =>
      obtain ⟨x,r,u,g,j⟩ := ih
      obtain ⟨y,v,f,l,o⟩ := next u j (w (k+n))
      exact ⟨y,by simp [follow,r,f],l,.snoc g v,o⟩
  obtain ⟨x,r,u,g,j⟩ := loop m
  obtain ⟨y,_,f,_⟩ := next u j (w (k+m))
  refine ⟨x,y,r,u,g,j,?_,by simp [follow,r,f]⟩
  rw [respond,f]; rfl

/-- Two initial holds reach a viable state. All later inputs are free.
The selected run returns the prescribed frames and has the exact locked
bill of a legal expanded execution for every prefix. -/
theorem positive (b : Bank) (h : w 0 = false) (j : w 1 = false) (m : ℕ) :
    ∃ x y, follow w 2 z00 m = some x ∧
      respond x (w (2+m)) (banks w b (2+m)) = some (y,(runFixed w b false).frame (2+m)) ∧
      licence b w (2+m) (window (runFixed w b false) (2+m)) ∧
      Paid b false (observed w (2+m)) (spent (runFixed w b false) (2+m)) := by
  have a : Trace w false 2 z00 := .snoc (.snoc (t := p00) .nil
    (by rw [h]; decide)) (by rw [j]; decide)
  obtain ⟨x,y,r,_,g,_,f,_⟩ := winning_run b a (by decide) rfl m
  exact ⟨x,y,r,f,licensed g b,(price_iff _ _ _ _).mpr (spent_eq _ _ _ _)⟩

/-- A later deviation releases the stream-level promise. The earlier
second miss remains forbidden in a policy shared with the test stream. -/
theorem stricter (b : Bank) :
    let u := fun i : ℕ => decide (i = 1 ∨ i = 2)
    licence b u 3 (window (runFixed u b false) 3) ∧ ¬ Capped u false 3 := by
  intro u
  constructor
  · refine ⟨false,rfl,fun bit e => ?_⟩
    have x := congrFun e 1
    have y := congrFun e 3
    cases bit <;> contradiction
  · intro g
    have a : Agrees u 3 true := by
      intro i h
      have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases t with rfl|rfl|rfl <;> rfl
    exact (by decide : ¬ loss false (observed u 3) ≤ 1) (g 3 le_rfl true a)

/-- A fixed adversarial word cannot certify this rejection. With the
second bit known in advance, every stream has a single default passing
even the strengthened prefix tests at all horizons. -/
theorem fixed_word (w : ℕ → Bool) (n : ℕ) : ∃ t, Trace w (w 1) n t := by
  apply trace_iff.mpr
  intro i _ b h
  by_cases z : i ≤ 1
  · have y : i = 0 ∨ i = 1 := by omega
    rcases y with rfl | rfl
    · simp [observed,loss]
    · simp [observed,loss,miss]; split <;> omega
  have a : w 1 = b := h 1 (by omega)
  have e := observed_eq h
  have u := hindsight 1 b (taggedBank false) i
  rw [charge] at u
  rw [a,e]; omega

/-- The abstract selector uses the false switch on a reachable input
prefix. No exposed bank or output is needed to enable the loop. -/
theorem borrowed :
    visible.pick visible.win .p0 true = some ((),.t) ∧
    visible.pick visible.win .t true = some ((),.t) ∧
    Safety.resolve full erase hide t01 true ((),.t) = none ∧
    Safety.resolve full erase hide t11 true ((),.t) = some (true,t11) := by decide

#eval (respond z00 true (taggedBank false)).map fun r =>
  (r.1,r.2.occurrence () (),taggedReadouts.output r.2)
#eval (respond x10 true (taggedBank false)).map fun r =>
  (r.1,r.2.occurrence () (),taggedReadouts.output r.2)

end Incidence.FeedbackControls.Monitor
