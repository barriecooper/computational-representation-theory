module

public import CRT.Examples.Feedback.Preview
public import CRT.Representations.Feedback.HistoryPolicy

/-!
# One preview decision for an unbounded stream

`separation` fixes the bad stream before the excess threshold. Both
installations run on the same request with distinct occurrence values.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Switching
open TimeExpansion Slice.Request Specialized

/-- Run the deterministic bank update, with the initial bank included. -/
def banks (u : ℕ → Bool) (s : Bank) : ℕ → Bank
  | 0 => s
  | n+1 => (taggedStep (u n) (banks u s n)).1

/-- Visible request independent of installation. -/
def request (u : ℕ → Bool) (s : Bank) : toggleSlice.Request taggedGate Bool Bool :=
  ⟨taggedReadouts,s,u,fun n => (taggedStep (u n) (banks u s n)).2⟩

/-- A complete infinite execution for a single persistent default. -/
def runFixed (u : ℕ → Bool) (s : Bank) (b : Bool) : (request u s).History where
  bank := banks u s
  frame n := (taggedTick b (u n) (banks u s n)).val
  first := rfl
  tick n := (taggedTick b (u n) (banks u s n)).property

/-- The expanded occurrence at each retained tick records the decision. -/
theorem installed (u : ℕ → Bool) (s : Bank) (b : Bool) {n : ℕ} (i : Fin n) :
    ((window (runFixed u s b) n).val.occurrence () (i,())).2.2 = b := rfl

/-- All observed bits up to the horizon in service order. -/
def observed (u : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => observed u n ++ [u n]

/-- Account for actual tags and inputs, adding one bank after each tick. -/
def spent {u : ℕ → Bool} {s : Bank} (x : (request u s).History) : ℕ → ℕ
  | 0 => 1
  | n+1 => spent x n + 1 + (code ((x.frame n).occurrence () ()).2.2
      (taggedReadouts.input (x.frame n))).length

/-- The tagged infinite runner pays exactly the finite licensed bill. -/
theorem spent_eq (u : ℕ → Bool) (s : Bank) (b : Bool) (n : ℕ) :
    spent (runFixed u s b) n = bill b (observed u n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spent (runFixed u s b) n + 1 + (code b (u n)).length = _
    rw [ih,observed]
    simp [bill]
    omega

/-- Both streams begin with k holds, then repeat the chosen bit forever. -/
def stream (k : ℕ) (b : Bool) (i : ℕ) := if i < k then false else b

/-- The selector cannot distinguish the two inputs during preview. -/
theorem common (k : ℕ) (b : Bool) (n : ℕ) (h : n ≤ k) :
    observed (stream k b) n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [observed,ih (by omega),stream,ite_eq_left (by omega),List.replicate_succ']

/-- After preview the suffix length can be chosen arbitrarily. -/
theorem tail_word (k : ℕ) (b : Bool) (t : ℕ) :
    observed (stream k b) (k+t) = List.replicate k false ++ List.replicate t b := by
  induction t with
  | zero => simp [common]
  | succ t ih =>
    rw [← Nat.add_assoc,observed,ih,stream,ite_eq_right (by omega),List.append_assoc,
      List.replicate_succ']

/-- Each stream separately has a coherent execution with at most k misses
over every prefix, including shorter prefixes and the empty request. -/
theorem hindsight (k : ℕ) (b : Bool) (s : Bank) (n : ℕ) :
    spent (runFixed (stream k b) s b) n ≤ 1 + 2*n + k := by
  rw [spent_eq,fixed_accounting]
  rcases le_total n k with h | h
  · rw [common _ _ _ h,List.length_replicate,block_loss]
    split <;> omega
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [tail_word,loss_join,block_loss,block_loss]
    simp only [List.length_append,List.length_replicate,ite_true]
    split <;> omega

/-- One bad stream for the whole rule, with actual expenditure exceeding
the fixed hindsight comparator by arbitrarily much. -/
theorem separation (k : ℕ) (s : Bank) (choose : List Bool → Bool) :
    ∃ b, ∀ r : ℕ, ∃ n, k ≤ n ∧
      offline (observed (stream k b) n) + r <
        spent (runFixed (stream k b) s (choose (observed (stream k b) k))) n := by
  let d := choose (List.replicate k false)
  refine ⟨!d,fun r => ⟨k+(k+r+1),by omega,?_⟩⟩
  rw [spent_eq,common k _ k le_rfl,tail_word]
  change offline _ + r < bill d _
  generalize hd : d = c
  cases c <;> simp [offline,fixed_accounting,loss_join,block_loss] <;> omega

/-- With the opposite tail, the unique optimum at one tick and the
unique optimum at three ticks require incompatible expanded tags. -/
theorem incompatible (s : Bank) :
    let x := runFixed (stream 1 true) s
    (∀ b, spent (x b) 1 = offline [false] ↔ b = false) ∧
    (∀ b, spent (x b) 3 = offline [false,true,true] ↔ b = true) ∧
    cut (show 1 ≤ 3 by decide) (window (x true) 3) ≠ window (x false) 1 := by
  intro x
  refine ⟨?_,?_,?_⟩
  · intro b; rw [spent_eq]; cases b <;> decide
  · intro b; rw [spent_eq]; cases b <;> decide
  · rw [Slice.Request.compatible]
    intro h
    have e := congrArg (fun a => (a.val.occurrence () (0,())).2.2) h
    exact Bool.noConfusion (show true = false from e)

/-- In the policy comparison charge at most one miss on every prefix
of the two test streams. Other inputs still require a locked execution. -/
def licence (s : Bank) (w : ℕ → Bool) (n : ℕ) (a : (request w s).Window n) :=
  ∃ d, a = window (runFixed w s d) n ∧
    ∀ b, w = stream 1 b → ∀ i ≤ n, spent (runFixed w s d) i ≤ 1 + 2*i + 1

/-- The same default witnesses the licence after restriction. -/
theorem licence_stable (s : Bank) (w : ℕ → Bool) : Stable (licence s w) := by
  rintro m n h _ ⟨d,rfl,g⟩
  exact ⟨d,Slice.Request.compatible _ _,fun b e i l => g b e i (l.trans h)⟩

/-- Every stream separately has a single licensed history at all depths. -/
theorem separately (s : Bank) (w : ℕ → Bool) :
    ∃ x : (request w s).History, ∀ n, licence s w n (window x n) := by
  refine ⟨runFixed w s (w 1),fun _ => ⟨_,rfl,?_⟩⟩
  rintro b rfl i _
  exact hindsight 1 b s i

/-- The two branches already prevent a policy tree at depth three.
Their first hidden tags would have to agree. -/
theorem no_policy (s : Bank) :
    ¬ Nonempty (Policy (read := taggedReadouts) (start := s)
      (out := fun w => (request w s).output) (licence s) 3) := by
  rintro ⟨p⟩
  have g := p.share 1 (by decide) (stream 1 false) (stream 1 true)
    (by intro i h; simp [stream,h])
  obtain ⟨d,e,a⟩ := p.legal (stream 1 false)
  obtain ⟨f,j,b⟩ := p.legal (stream 1 true)
  rw [e,j] at g
  have eq : d = f := congrArg (fun z => (z.occurrence () (0,())).2.2) g
  subst f
  have u := a false rfl 3 le_rfl
  have v := b true rfl 3 le_rfl
  rw [spent_eq] at u v
  cases d
  · exact (by decide : ¬ bill false (observed (stream 1 true) 3) ≤ 1+2*3+1) v
  · exact (by decide : ¬ bill true (observed (stream 1 false) 3) ≤ 1+2*3+1) u

/-- There are at most two licensed continuations, even at the root. -/
theorem licence_branch (s : Bank) (w : ℕ → Bool) : Branches (licence s w) := by
  intro n x _
  apply Finite.of_injective (fun a => Classical.choose a.property)
  intro y z h
  apply Subtype.ext
  apply Subtype.ext
  exact (Classical.choose_spec y.property).1.trans
    ((congrArg (fun d => window (runFixed w s d) (n+1)) h).trans
      (Classical.choose_spec z.property).1.symm)

/-- Pointwise solvability fails to give one causal implementation even
when only two streams carry the budget obligation. -/
theorem no_causal (s : Bank) :
    ¬ ∃ x : ∀ w, (request w s).History,
      (∀ w n, licence s w n (window (x w) n)) ∧
      ∀ n u v, (∀ i < n, u i = v i) → (window (x u) n).val = (window (x v) n).val := by
  intro h
  exact no_policy s ((causal_iff (read := taggedReadouts) (start := s)
    (out := fun w => (request w s).output) (licence s) (licence_stable s)
    (licence_branch s)).mp h 3)

end Incidence.FeedbackControls.Switching
