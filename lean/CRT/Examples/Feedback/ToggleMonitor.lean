module

public import CRT.Examples.Feedback.ToggleSafety
public import CRT.Examples.Feedback.PreviewStream

/-!
# What the finite monitor remembers

`trace_iff` compares actual locked transitions with prefix charges.
The counter is meaningful only while some designated stream remains
possible. Nothing releases the installation.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Monitor
open State Switching

/-- Current persistent installation, empty at the root. -/
def lock : State → Option Bool
  | start => none
  | p00 | z00 | t01 | x00 => some false
  | p11 | t11 | x10 => some true

/-- Which designated continuations remain possible? -/
def active : State → Bool → Bool
  | start, _ | p00, _ | p11, _ => true
  | z00, b => !b
  | t01, b | t11, b => b
  | x00, _ | x10, _ => false

/-- Miss counter reset to zero after leaving the test language. -/
def count : State → ℕ
  | p11 | t01 | t11 => 1
  | _ => 0

/-- First input must be a hold. Later inputs must equal the tail bit. -/
def expected (s : State) (b : Bool) := if s = start then false else b

/-- All remaining tails must respect the updated miss cap. -/
def Allowed (s : State) (i d : Bool) : Prop :=
  (lock s = none ∨ lock s = some d) ∧
    ∀ b, active s b = true → i = expected s b → count s + miss d i ≤ 1

/-- Read a transition for the specified installation, if it exists. -/
def advance (s : State) (i d : Bool) :=
  ((row s i).find? fun r => r.1 == d).map Prod.snd

/-- The row test is exact, including the two possible initial defaults. -/
theorem allowed (s : State) (i d : Bool) :
    (advance s i d).isSome = true ↔ Allowed s i d := by
  unfold Allowed
  cases s <;> cases i <;> cases d <;> decide

/-- Local interpretation of each listed response. -/
theorem update (s : State) (i d : Bool) (t : State) (h : (d,t) ∈ row s i) :
    lock t = some d ∧ (lock s = none ∨ lock s = some d) ∧
    (∀ b, active t b = true ↔ active s b = true ∧ i = expected s b) ∧
    (∀ b, active t b = true → count t = count s + miss d i ∧ count t ≤ 1) := by
  cases s <;> cases i <;> cases d <;> simp [row] at h <;> subst t <;> decide

/-- The search function returns only listed, correctly labelled moves. -/
theorem advance_mem {s t : State} {i d : Bool} (e : advance s i d = some t) :
    (d,t) ∈ row s i := by
  unfold advance at e
  cases h : (row s i).find? (fun r => r.1 == d) with
  | none => simp [h] at e
  | some r =>
    have a := List.mem_of_find?_eq_some h
    have g := List.find?_some h
    simp [h] at e
    have p : r.1 = d := by simpa using g
    rw [← p,← e]
    exact a

/-- Agreement concerns the observed prefix, never an infinite equality test. -/
def Agrees (w : ℕ → Bool) (n : ℕ) (b : Bool) := ∀ i < n, w i = stream 1 b i

/-- One further tick of prefix agreement. -/
theorem agrees_succ (w : ℕ → Bool) (n : ℕ) (b : Bool) :
    Agrees w (n+1) b ↔ Agrees w n b ∧ w n = stream 1 b n := by
  constructor
  · exact fun h => ⟨fun i a => h i (by omega),h n (by omega)⟩
  · rintro ⟨h,e⟩ i a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl | g
    · exact e
    · exact h i g

/-- Semantic state invariant for a fixed installation. -/
structure Records (w : ℕ → Bool) (d : Bool) (n : ℕ) (s : State) : Prop where
  initial : s = start ↔ n = 0
  stored : lock s = none ∨ lock s = some d
  tails : ∀ b, active s b = true ↔ Agrees w n b
  costs : ∀ b, Agrees w n b → count s = loss d (observed w n) ∧ count s ≤ 1

variable {w : ℕ → Bool} {d : Bool} {n : ℕ} {s t : State}

/-- The current observable input suffices to update both tests. -/
theorem Records.next (h : Records w d n s) (b : Bool) :
    expected s b = stream 1 b n := by
  simp [expected,stream,h.initial]

/-- Each executed move preserves the semantic invariant. -/
theorem Records.move (h : Records w d n s) (a : (d,t) ∈ row s (w n)) :
    Records w d (n+1) t := by
  obtain ⟨e,_,f,g⟩ := update _ _ _ _ a
  have j (b) : active t b = true ↔ Agrees w (n+1) b := by
    rw [f,h.tails,h.next,agrees_succ]
  refine ⟨?_,.inr e,j,?_⟩
  · constructor
    · rintro rfl; contradiction
    · omega
  · intro b u
    obtain ⟨v,r⟩ := g b ((j b).mpr u)
    refine ⟨?_,r⟩
    rw [v,(h.costs b ((agrees_succ _ _ _).mp u).1).1,observed,loss_join]
    simp [loss]

/-- All prefixes up to this horizon still matching a test stream cost
at most one miss. Other prefixes have no active charge cap. -/
def Capped (w : ℕ → Bool) (d : Bool) (n : ℕ) :=
  ∀ i ≤ n, ∀ b, Agrees w i b → loss d (observed w i) ≤ 1

/-- A complete path for the specified installation in the listed arena. -/
inductive Trace (w : ℕ → Bool) (d : Bool) : ℕ → State → Prop where
  | nil : Trace w d 0 start
  | snoc {n : ℕ} {s t : State} : Trace w d n s → (d,t) ∈ row s (w n) → Trace w d (n+1) t

/-- Every run retains the installed bit and pays the required bills. -/
theorem sound (a : Trace w d n s) : Records w d n s ∧ Capped w d n := by
  induction a with
  | nil =>
    refine ⟨⟨by simp,.inl rfl,fun b => by simp [active,Agrees],fun _ _ => by simp [count,observed,loss]⟩,?_⟩
    intro i hi _ _
    have : i = 0 := by omega
    subst i; simp [observed,loss]
  | @snoc n s t _ e ih =>
    have g := ih.1.move e
    refine ⟨g,fun i l b f => ?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl | y
    · exact (g.costs b f).1 ▸ (g.costs b f).2
    · exact ih.2 i (Nat.le_of_lt_succ y) b f

/-- Conversely every prefix-safe fixed run is implemented by these rows. -/
theorem trace_iff : (∃ s, Trace w d n s) ↔ Capped w d n := by
  refine ⟨fun ⟨_,a⟩ => (sound a).2,?_⟩
  induction n with
  | zero => exact fun _ => ⟨_,.nil⟩
  | succ n ih =>
    intro c
    obtain ⟨s,a⟩ := ih (fun i l => c i (by omega))
    have h := (sound a).1
    have g : Allowed s (w n) d := by
      refine ⟨h.stored,fun b u v => ?_⟩
      rw [h.next] at v
      have y := (h.tails b).mp u
      rw [(h.costs b y).1]
      have z := c (n+1) le_rfl b ((agrees_succ _ _ _).mpr ⟨y,v⟩)
      simpa [observed,loss_join,loss] using z
    have e := (allowed _ _ _).mpr g
    cases j : advance s (w n) d with
    | none => simp [j] at e
    | some t => exact ⟨t,.snoc a (advance_mem j)⟩

end Incidence.FeedbackControls.Monitor
