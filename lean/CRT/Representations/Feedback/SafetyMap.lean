module

public import CRT.Representations.Feedback.Safety

/-!
# Which safety responses survive a change of state?

Use `Image` for an existential summary. Forward simulation preserves
existence. The stronger `Back` condition lifts even a specified causal
strategy, using the concrete representative to realise the response.
-/

@[expose] public section
namespace Incidence.Safety
variable {S T I A B : Type} (G : Safety S I A) (H : Safety T I B)
  (q : S → T) (label : A → B)

/-- Compare action and successor together. Inputs remain unchanged. -/
def project (r : A × S) := (label r.1,q r.2)

/-- Every concrete response appears downstairs for the same input. -/
def Forward := ∀ s i r, r ∈ G.row s i → project q label r ∈ H.row (q s) i

/-- A row in the summary is the union over its representatives. -/
def Image := ∀ t i r, r ∈ H.row t i ↔
  ∃ s, q s = t ∧ ∃ a ∈ G.row s i, project q label a = r

/-- Lift every legal response at every representative of its source. -/
def Back := ∀ s i r, r ∈ H.row (q s) i → ∃ a ∈ G.row s i, project q label a = r

/-- Local repair criterion. States in one block must have the same
response sets after applying the proposed projection. -/
def Uniform := ∀ s t, q s = q t → ∀ i r, r ∈ G.row t i →
  ∃ a ∈ G.row s i, project q label a = project q label r

/-- Existential images always simulate forward. -/
theorem image_forward (h : Image G H q label) : Forward G H q label :=
  fun s _i r a => (h _ _ _).mpr ⟨s,rfl,r,a,rfl⟩

/-- For existential images uniformity characterises full back-lifting. -/
theorem repair (h : Image G H q label) : Back G H q label ↔ Uniform G q label := by
  constructor
  · intro b s t e i r a
    apply b
    rw [e]
    exact image_forward G H q label h t i r a
  · intro u s i r a
    obtain ⟨t,e,x,g,rfl⟩ := (h _ _ _).mp a
    exact u s t e.symm i x g

variable [DecidableEq S] [DecidableEq T]
/-- Winning-region reflection only needs realisations of the chosen
winning responses at representatives of winning blocks. No constraint
is placed on moves among losing states or their rejection depths. -/
theorem reflect_selected
    (h : ∀ s, q s ∈ H.win → ∀ i r, H.pick H.win (q s) i = some r →
      ∃ a ∈ G.row s i, project q label a = r)
    (s : S) (e : q s ∈ H.win) : s ∈ G.win := by
  suffices ∀ n x, q x ∈ H.win → x ∈ G.live n from this _ s e
  intro n
  induction n with
  | zero => exact fun x _ => G.covers x
  | succ n ih =>
    intro x u
    apply (G.succ _ _).mpr
    intro i
    obtain ⟨r,_,a,b⟩ := H.selected u i
    obtain ⟨y,g,rfl⟩ := h x u i r a
    exact ⟨y,g,ih _ b⟩


/-- Survival transports from a single representative through every round. -/
theorem forward (h : Forward G H q label) (n : ℕ) (s : S) (e : s ∈ G.live n) :
    q s ∈ H.live n := by
  induction n generalizing s with
  | zero => exact H.covers _
  | succ n ih =>
    apply (H.succ _ _).mpr
    intro i
    obtain ⟨r,a,b⟩ := (G.succ _ _).mp e i
    exact ⟨_,h s i r a,ih _ b⟩

/-- Projected viability concerns existence. It need not descend a selector. -/
theorem forward_win (h : Forward G H q label) {s : S} (e : s ∈ G.win) :
    q s ∈ H.win :=
  forward G H q label h _ _ (G.invariant (by rw [G.fixed]) _ e)

/-- Back-lifting reflects each finite test and hence the failure horizon. -/
theorem reflect_live (h : Back G H q label) (n : ℕ) (s : S) (e : q s ∈ H.live n) :
    s ∈ G.live n := by
  induction n generalizing s with
  | zero => exact G.covers _
  | succ n ih =>
    apply (G.succ _ _).mpr
    intro i
    obtain ⟨r,a,b⟩ := (H.succ _ _).mp e i
    obtain ⟨x,g,rfl⟩ := h s i r a
    exact ⟨x,g,ih _ b⟩

/-- A winning abstract state is sufficient when each move lifts locally. -/
theorem reflect_win (h : Back G H q label) {s : S} (e : q s ∈ H.win) :
    s ∈ G.win :=
  reflect_live G H q label h _ _ (H.invariant (by rw [H.fixed]) _ e)

variable [DecidableEq B]

/-- Resolve a proposed abstract response by scanning the concrete row. -/
def resolve (s : S) (i : I) (r : B × T) :=
  (G.row s i).find? fun a => decide (project q label a = r)

omit [DecidableEq S] in
/-- The returned response has the requested label and next block. -/
theorem resolved (h : Back G H q label) (s : S) (i : I) (r : B × T)
    (a : r ∈ H.row (q s) i) :
    ∃ x ∈ G.row s i, resolve G q label s i r = some x ∧ project q label x = r := by
  obtain ⟨x,g,rfl⟩ := h s i r a
  unfold resolve
  cases e : (G.row s i).find? (fun y => decide (project q label y = project q label x)) with
  | none => exact (List.find?_eq_none.mp e x g (by simp)).elim
  | some y =>
    have u := List.find?_some e
    exact ⟨y,List.mem_of_find?_eq_some e,rfl,by simpa using u⟩

/-- Replay a chosen abstract rule from the actual concrete state. Only
the residual rule and current representative are needed after a tick. -/
def refineRule (p : Rule T I B) (s : S) : Rule S I A
  | [], i => (p [] i).bind (resolve G q label s i)
  | j::w, i => ((p [] j).bind (resolve G q label s j)).bind fun a =>
      refineRule (fun v => p (j::v)) a.2 w i

omit [DecidableEq S] in
/-- Refinement works for every horizon of the same history-dependent rule. -/
theorem lift_service (h : Back G H q label) (n : ℕ) (p : Rule T I B) (s : S)
    (e : H.Serves p (q s) n) : G.Serves (refineRule G q label p s) s n := by
  induction n generalizing p s with
  | zero => trivial
  | succ n ih =>
    intro i
    obtain ⟨r,a,u,b⟩ := e i
    obtain ⟨x,g,v,rfl⟩ := resolved G H q label h s i r a
    refine ⟨x,g,by simp [refineRule,u,v],?_⟩
    have w : (fun t => refineRule G q label p s (i::t)) =
        refineRule G q label (fun t => p (i::t)) x.2 := by
      funext t j; simp [refineRule,u,v]
    rw [w]
    exact ih _ _ b

end Incidence.Safety
