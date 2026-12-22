module

public import CRT.Examples.Feedback.Preview
public import CRT.Representations.Feedback.HistoryBudget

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

end Incidence.FeedbackControls.Switching
