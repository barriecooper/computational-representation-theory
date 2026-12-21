module

public import CRT.Examples.Feedback.CompositionControls
public import CRT.Representations.Feedback.SharedRunner

/-!
# A shared runner costs an extra instruction

Try `#check Incidence.FeedbackControls.Specialized.price`. A Boolean
specialisation is the default unary instruction (copy or negate). Each
tick issues it and, on a miss, a correcting negation. The occurrence tag
records the default, even on a miss. We charge each issued instruction
and each bank once, with no fee for dispatch. This is an execution tariff
for two programs, not a lower bound for arbitrary Boolean circuits.
-/

@[expose] public section

namespace Incidence.FeedbackControls.Specialized

open TimeExpansion TimeExpansion.SharedRunner

/-- Instructions in issue order. False copies and true negates. -/
def code (k i : Bool) : List Bool := if k = i then [k] else [k,true]

/-- Both specialisations compute the same transition for every prior bit. -/
theorem executes (k i s : Bool) :
    (code k i).foldl (fun v op => signal op v) s = signal i s := by
  cases k <;> cases i <;> cases s <;> rfl

/-- One complete expanded tick with its actual input, output and endpoints. -/
abbrev Tick (i s : Bool) := Slice.FramedAssignments taggedReadouts
  (fun t => [i].get t) (fun _ => signal i s) (taggedBank s) (taggedBank (signal i s))

/-- The hidden occurrence must record the installed default. -/
def permits {i s : Bool} (k : Bool) (p : Tick i s) : Prop :=
  (p.val.occurrence () (0,())).2.2 = k

/-- Every default has a realisation, including at repeated states. -/
theorem realizes (k i s : Bool) :
    permits (i := i) (s := s) k (taggedExpansion k i (taggedBank s)) := rfl

/-- Two endpoint records plus all issued instructions. -/
def localCost {i s : Bool} (k : Bool) (_ : Tick i s) := 2 + (code k i).length

/-- The hit price is attained and no assignment can avoid the first instruction. -/
theorem one (i s : Bool) : Minimum (permits (i := i) (s := s)) localCost 3 := by
  refine ⟨⟨i,_,realizes i i s, by simp [localCost,code]⟩, ?_⟩
  intro k p _
  simp only [localCost,code]
  split <;> simp

/-- Actual expansion split with outer banks and both readouts fixed. -/
def cut (i j s : Bool) := Slice.splitFramedEquiv taggedReadouts
  (fun t => [i].get t) (fun t => [j].get t)
  (fun _ => signal i s) (fun _ => signal j (signal i s))
  (taggedBank s) (taggedBank (signal j (signal i s)))

/-- Whole witnesses restricted to the predicted middle bank. -/
abbrev Whole (i j s : Bool) := {p // (cut i j s p).1 = taggedBank (signal i s)}

/-- Both halves must use the same instruction default. -/
def legal (i j s : Bool) := Shared (atMiddle (cut i j s) (taggedBank (signal i s)))
  (permits (i := i) (s := s)) (permits (i := j) (s := signal i s))

/-- Three distinct bank positions, even when values repeat. -/
def total {i j s : Bool} (k : Bool) (_ : Whole i j s) :=
  3 + (code k i ++ code k j).length

/-- Cost of the expanded run counts the shared bank once. -/
theorem accounting (i j s k : Bool) (w : Whole i j s) :
    total k w + 1 =
      localCost (i := i) (s := s) k ((atMiddle (cut i j s) (taggedBank (signal i s))) w).1 +
      localCost (i := j) (s := signal i s) k ((atMiddle (cut i j s) (taggedBank (signal i s))) w).2 := by
  simp only [total,localCost,List.length_append]
  omega

/-- Exact optimum over both defaults and all permitted full assignments.
Opposite inputs cost six instead of the local prediction five. Equal inputs
cost five. In both cases the gluing inverse supplies a whole execution. -/
theorem price (i j s : Bool) : Minimum (legal i j s) total (if i = j then 5 else 6) := by
  let e := atMiddle (cut i j s) (taggedBank (signal i s))
  let p : Tick i s := taggedExpansion i i (taggedBank s)
  let q : Tick j (signal i s) := taggedExpansion i j (taggedBank (signal i s))
  have ok : legal i j s i (e.symm (p,q)) := by
    change permits (i := i) (s := s) i (e (e.symm (p,q))).1 ∧
      permits (i := j) (s := signal i s) i (e (e.symm (p,q))).2
    rw [e.apply_symm_apply]
    exact ⟨realizes _ _ _, realizes _ _ _⟩
  refine ⟨⟨i,_,ok,?_⟩, ?_⟩
  · by_cases h : i = j <;> simp [total,code,h]
  intro k w hw
  have bound := lower e (accounting i j s) (one i s) (one j (signal i s)) k w hw
  by_cases h : i = j
  · simp [h] at bound ⊢
    omega
  by_cases hk : k = i
  · subst k
    simp [total,code,h]
  by_cases hj : k = j <;> simp [total,code,h,hk,hj,Ne.symm h]

/-- The shared runner test detects exactly the input diagonal, regardless
of the starting bit. Thus retaining the bank alone loses optimality. -/
theorem compatible (i j s : Bool) :
    (∃ (k : Bool) (p : Tick i s) (q : Tick j (signal i s)),
      (permits k p ∧ localCost k p = 3) ∧ (permits k q ∧ localCost k q = 3)) ↔ i = j := by
  rw [← optimal_iff _ (accounting i j s) (one i s) (one j (signal i s)) (price i j s)]
  by_cases h : i = j <;> simp [h]

/-- Carry the default beside the state bit. Only the updated bit is emitted. -/
def machine : Delayed.Step Bool (Bool × Bool) Bool := fun i v =>
  let t := (code v.1 i).foldl (fun s op => signal op s) v.2
  ((v.1,t),t)

/-- Forgetting the default preserves every finite future output trace.
It does not recover the occurrence required by `permits`. -/
theorem sameFuture (xs : List Bool) (s k k' : Bool) :
    (Delayed.Step.run machine xs (k,s)).2 = (Delayed.Step.run machine xs (k',s)).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [Delayed.Step.run,machine,executes]
    exact congrArg (List.cons (signal i s)) (ih _)

/-- With one unit for communicating the default, conditional optima glue.
This computes the augmented price for each runner before minimising over it. -/
theorem augmented (i j s k : Bool) :
    ∃ w, legal i j s k w ∧ total k w + 1 + 1 =
      (2 + (code k i).length) + (2 + (code k j).length) + 1 ∧
      ∀ v, legal i j s k v → total k w + 1 ≤ total k v + 1 :=
  conditioned _ (accounting i j s) k 1 _ _ (realizes k i s)
    (realizes k j (signal i s)) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end Incidence.FeedbackControls.Specialized
