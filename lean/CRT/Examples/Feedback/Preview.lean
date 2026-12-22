module

public import CRT.Examples.Feedback.Continuation

/-!
# Price of installing one default after a preview

`price_iff` eliminates the complete licensed assignments for the cost
calculation. `minimax` bounds every deterministic choice on exactly the
observed prefix and attains the bound by replay with its majority.
-/

@[expose] public section
namespace Incidence.FeedbackControls.Switching
open TimeExpansion.PricedPath Specialized

/-- A bill is witnessed by an actual tagged execution of the locked path.
Installation is free and the same default must serve the entire replay. -/
def Paid (s : Bank) (k : Bool) (w : List Bool) (p : ℕ) :=
  ∃ a : Frame w s, ∃ c, Path locked (some k) w (word a) c ∧ p = totalPrice w c

/-- One bank per position plus the actual issued instructions. -/
def bill (k : Bool) (w : List Bool) :=
  w.length + 1 + (w.map fun i => (code k i).length).sum

/-- In particular the empty execution costs one bank. -/
theorem fixed_accounting (k : Bool) (w : List Bool) :
    bill k w = 1 + 2*w.length + loss k w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [bill, List.map_cons, List.sum_cons, List.length_cons, issued, loss] at *
    omega

private theorem replay (k : Bool) (w : List Bool) :
    Path (edge 0) (some k) w (List.replicate w.length k) (loss k w) := by
  induction w with
  | nil => exact .nil _
  | cons i w ih =>
    rw [List.length_cons,List.replicate_succ,loss]
    exact .cons (by simp [edge,fee]) ih

/-- Reconstruction and converse for each installed implementation.
The unrestricted path is used only to build the required assignment. -/
theorem price_iff (s : Bank) (k : Bool) (w : List Bool) (p : ℕ) :
    Paid s k w p ↔ p = bill k w := by
  rw [fixed_accounting]
  constructor
  · rintro ⟨a,c,h,rfl⟩
    rw [((persistent _ _ _ _).mp h).2]
    rfl
  · rintro rfl
    obtain ⟨a,e⟩ := reconstruct (replay k w) s
    exact ⟨a,_,(persistent _ _ _ _).mpr ⟨e,rfl⟩,rfl⟩

/-- Hindsight may select either fixed default, once. -/
def offline (w : List Bool) := min (bill false w) (bill true w)

/-- Every legal bill dominates the comparator and one realises it. -/
theorem cheapest (s : Bank) (w : List Bool) :
    (∃ k, Paid s k w (offline w)) ∧ ∀ k p, Paid s k w p → offline w ≤ p := by
  simp only [price_iff,offline]
  constructor
  · rcases le_total (bill false w) (bill true w) with h | h
    · exact ⟨false,min_eq_left h⟩
    · exact ⟨true,min_eq_right h⟩
  · rintro k _ rfl
    cases k
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Excess above the cheapest fixed installation for this same input. -/
def regret (k : Bool) (w : List Bool) := bill k w - offline w

/-- The two miss counts partition the word. -/
theorem partition_loss (w : List Bool) : loss false w + loss true w = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [loss,miss] <;> omega

/-- Cancellation of identical base charges, with truncated subtraction. -/
theorem excess (k : Bool) (w : List Bool) :
    regret k w = loss k w - loss (!k) w := by
  cases k <;> simp only [regret,offline,fixed_accounting,Bool.not_true,Bool.not_false] <;> omega

/-- Concatenation adds misses when the installation persists. -/
theorem loss_join (k : Bool) (u v : List Bool) :
    loss k (u ++ v) = loss k u + loss k v := by
  induction u <;> simp [loss, *,Nat.add_assoc]

/-- Constant blocks either all hit or all miss. -/
theorem block_loss (k i : Bool) (n : ℕ) :
    loss k (List.replicate n i) = if k = i then 0 else n := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    rw [List.replicate_succ,loss,ih]
    unfold miss
    split <;> omega

/-- A deterministic rule sees only the prefix. It can be selected afresh
for each horizon and preview length. Ties here favour false. -/
def majority (u : List Bool) := decide (loss true u < loss false u)

/-- Candidate worst regret for a free preview of k of the n requests. -/
def radius (n k : ℕ) := n - 2*((k+1)/2)

/-- Upper bound after replaying the prefix as well as the unknown suffix. -/
theorem upper (u v : List Bool) :
    regret (majority u) (u ++ v) ≤ radius (u.length+v.length) u.length := by
  have := partition_loss u
  have := partition_loss v
  rw [excess,loss_join,loss_join]
  unfold majority radius
  by_cases h : loss true u < loss false u
  · simp only [decide_eq_true h,Bool.not_true]; omega
  · simp only [decide_eq_false h,Bool.not_false]; omega

/-- The suffix can oppose the chosen default after a balanced prefix. -/
theorem lower (n k : ℕ) (h : k ≤ n) (choose : List Bool → Bool) :
    ∃ u v : List Bool, u.length = k ∧ v.length = n-k ∧
      radius n k ≤ regret (choose u) (u ++ v) := by
  let u := List.replicate (k/2) false ++ List.replicate (k-k/2) true
  refine ⟨u,List.replicate (n-k) (!(choose u)),?_,List.length_replicate,?_⟩
  · simp only [u,List.length_append,List.length_replicate]; omega
  rw [excess,loss_join,loss_join,block_loss,block_loss]
  cases e : choose u <;> simp [u,loss_join,block_loss,radius] <;> omega

/-- Least attainable worst-case regret. Splitting into u and v enumerates
all words with exactly k observed bits, including k = n = 0. -/
theorem minimax (n k : ℕ) (h : k ≤ n) :
    IsLeast {r : ℕ | ∃ choose : List Bool → Bool, ∀ u v : List Bool,
      u.length = k → v.length = n-k → regret (choose u) (u ++ v) ≤ r} (radius n k) := by
  constructor
  · refine ⟨majority,fun u v a b => ?_⟩
    simpa only [a,b,Nat.add_sub_of_le h] using upper u v
  · rintro r ⟨choose,g⟩
    obtain ⟨u,v,a,b,e⟩ := lower n k h choose
    exact e.trans (g u v a b)

/-- The same sharp bound over actual charged witnesses, for every
initial bank. Both bills are attainable by `price_iff` and `cheapest`. -/
theorem paid_minimax (s : Bank) (n k : ℕ) (h : k ≤ n) :
    IsLeast {r : ℕ | ∃ choose : List Bool → Bool, ∀ u v : List Bool,
      u.length = k → v.length = n-k →
      ∀ p, Paid s (choose u) (u ++ v) p → p - offline (u ++ v) ≤ r} (radius n k) := by
  simpa only [price_iff, forall_eq, regret] using minimax n k h

end Incidence.FeedbackControls.Switching
