module

public import CRT.Examples.Feedback.SharedToggle
public import CRT.Representations.Feedback.PricedPath

/-!
# Priced switching on tagged toggles

Use `blocks` for the offline optimum on two constant blocks. For example,
two toggles followed by two holds justify paying one to change defaults.
We track only excess over one instruction and one new bank per tick,
with one initial bank. A default change has a stipulated fee d. Inspect
`sharp` before discarding a more expensive prefix at the same visible bit.
-/

@[expose] public section

namespace Incidence.FeedbackControls.Switching

open TimeExpansion.PricedPath TimeExpansion.Replacement Specialized

/-- Installation is free initially. Only changing a present default costs d. -/
def fee (d : Nat) (p : Option Bool) (k : Bool) : Nat :=
  if p = none ∨ p = some k then 0 else d

/-- An instruction beyond the first is needed exactly on a miss. -/
def miss (k i : Bool) : Nat := if k = i then 0 else 1

/-- Reconcile excess with the actual instruction stream of the specialised runner. -/
theorem issued (k i : Bool) : (code k i).length = 1 + miss k i := by
  cases k <;> cases i <;> rfl

/-- All switches are available. Dispatch itself and communication are uncharged. -/
def edge (d : Nat) (i : Bool) (p : Option Bool) (k : Bool) (c : Nat) : Prop :=
  c = fee d p k + miss k i

/-- Include both endpoint positions, even when their values coincide. -/
def totalPrice (xs : List Bool) (c : Nat) := 1 + 2 * xs.length + c

/-- The suffix already pays its incoming switch. Add back just one bank. -/
theorem seam (xs ys : List Bool) (a b : Nat) :
    totalPrice (xs ++ ys) (a+b) + 1 = totalPrice xs a + totalPrice ys b := by
  simp only [totalPrice,List.length_append]
  omega

/-- Number of extra instructions issued by a persistent default. -/
def loss (k : Bool) : List Bool → Nat
  | [] => 0
  | i :: xs => miss k i + loss k xs

private theorem uniform (k i : Bool) (m : Nat) (xs : List Bool) :
    loss k (List.replicate m i ++ xs) = (if k = i then 0 else m) + loss k xs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,loss,ih]
    by_cases h : k = i <;> simp [miss,h]; omega

private theorem stay (d : Nat) (k : Bool) (xs : List Bool) :
    Path (edge d) (some k) xs (List.replicate xs.length k) (loss k xs) := by
  induction xs with
  | nil => exact .nil _
  | cons i xs ih =>
    rw [List.length_cons,List.replicate_succ,loss]
    exact .cons (by simp [edge,fee]) ih

private theorem start (d : Nat) (p : Option Bool) (k i : Bool) (xs : List Bool) :
    Path (edge d) p (i::xs) (k::List.replicate xs.length k)
      (fee d p k + loss k (i::xs)) := by
  rw [loss,← Nat.add_assoc]
  exact .cons rfl (stay d k xs)

/-- Any schedule below the switch threshold has the cost of one constant
default compatible with the incoming runner. This includes empty words. -/
theorem dichotomy {d c : Nat} {p : Option Bool} {xs ks : List Bool}
    (h : Path (edge d) p xs ks c) :
    d ≤ c ∨ ∃ k, (p = none ∨ p = some k) ∧ c = loss k xs := by
  induction h with
  | nil p =>
    cases p with
    | none => exact .inr ⟨false,.inl rfl,rfl⟩
    | some k => exact .inr ⟨k,.inr rfl,rfl⟩
  | @cons i p k a xs ks b e _ ih =>
    unfold edge fee at e
    split at e
    · rename_i hp
      rcases ih with h|⟨j,hj,hb⟩
      · exact .inl (by omega)
      simp at hj
      subst j
      exact .inr ⟨k,hp,by rw [loss]; omega⟩
    · exact .inl (by omega)

private theorem ends (k : Bool) (m : Nat) :
    exitState (some k) (List.replicate m k) = some k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,exitState,ih]

/-- All licensed schedules on two nonempty opposite blocks. The parameters
count ticks after the first in each block. Constant defaults and a single
change attain the three candidates, including ties. -/
theorem blocks (d m n : Nat) (i : Bool) :
    Opt (edge d) none (List.replicate (m+1) i ++ List.replicate (n+1) (!i))
      (min d (min (m+1) (n+1))) := by
  have cost (k : Bool) : loss k (List.replicate (m+1) i ++ List.replicate (n+1) (!i)) =
      (if k = i then 0 else m+1) + (if k = !i then 0 else n+1) := by
    rw [uniform]
    simpa [loss] using congrArg (fun z => (if k = i then 0 else m+1) + z)
      (uniform k (!i) (n+1) [])
  constructor
  · have fixed (k : Bool) : ∃ w, Path (edge d) none
        (List.replicate (m+1) i ++ List.replicate (n+1) (!i)) w
        ((if k = i then 0 else m+1) + (if k = !i then 0 else n+1)) := by
      rw [← cost,List.replicate_succ,List.cons_append]
      have u := start d none k i (List.replicate m i ++ List.replicate (n+1) (!i))
      simp only [fee, true_or, ↓reduceIte,Nat.zero_add] at u
      exact ⟨_,u⟩
    rcases le_total d (min (m+1) (n+1)) with h|h
    · rw [min_eq_left h]
      have l := start d none i i (List.replicate m i)
      have r := start d (some i) (!i) (!i) (List.replicate n (!i))
      have zero (j : Bool) (a : Nat) : loss j (List.replicate a j) = 0 := by
        simpa [loss] using uniform j j a []
      simp only [← List.replicate_succ,zero,List.length_replicate] at l r
      have he : exitState none (List.replicate (m+1) i) = some i := by
        rw [List.replicate_succ,exitState,ends]
      rw [← he] at r
      have g := join (edge d) l r
      rw [he] at g
      simp [fee] at g
      exact ⟨_,g⟩
    · rw [min_eq_right h]
      rcases le_total (m+1) (n+1) with a|a
      · rw [min_eq_left a]
        simpa using fixed (!i)
      · rw [min_eq_right a]
        simpa using fixed i
  · intro ks c g
    rcases dichotomy g with h|⟨k,_,hk⟩
    · omega
    rw [cost] at hk
    cases k <;> cases i <;> simp at hk <;> omega

/-- A suffix of d holds forces the full transfer price from a toggle
default. Starting with copy costs zero excess on exactly that request. -/
theorem sharp (d : Nat) :
    Opt (edge d) (some true) (List.replicate d false) d ∧
    Opt (edge d) (some false) (List.replicate d false) 0 := by
  have cost (k : Bool) : loss k (List.replicate d false) = (if k = false then 0 else d) := by
    simpa [loss] using uniform k false d []
  constructor
  · refine ⟨?_,?_⟩
    · have h := stay d true (List.replicate d false)
      rw [cost] at h
      exact ⟨_,h⟩
    · intro ks c h
      rcases dichotomy h with g|⟨k,hk,hc⟩
      · exact g
      simp at hk
      subst k
      rw [hc,cost]
      exact le_rfl
  · have h := stay d false (List.replicate d false)
    rw [cost] at h
    exact ⟨⟨_,h⟩,fun _ _ _ => Nat.zero_le _⟩

/-- After one toggle the cheaper prefix saves one instruction, yet loses
on d holds whenever d exceeds one. Both words give the same visible bit. -/
theorem wrongPrefix (d : Nat) (h : 1 < d) :
    Path (edge d) none [true] [true] 0 ∧ Path (edge d) none [true] [false] 1 ∧
    1 + 0 < 0 + d ∧ Opt (edge d) (some true) (List.replicate d false) d ∧
    Opt (edge d) (some false) (List.replicate d false) 0 := by
  have a := start d none true true []
  have b := start d none false true []
  simp [fee,loss,miss] at a b
  exact ⟨a,b,by omega,sharp d⟩

/-- Forbid a change outright. A runner must be installed before this
interval, as in conditioning on a fixed default. -/
def locked (i : Bool) (p : Option Bool) (k : Bool) (c : Nat) :=
  p = some k ∧ c = miss k i

/-- With no switching, precisely one word and one excess are possible. -/
theorem persistent (k : Bool) (xs ks : List Bool) (c : Nat) :
    Path locked (some k) xs ks c ↔ ks = List.replicate xs.length k ∧ c = loss k xs := by
  induction xs generalizing ks c with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .nil _
  | cons i xs ih =>
    rw [List.length_cons,List.replicate_succ,loss]
    constructor
    · intro h
      cases h with
      | cons e t =>
        obtain ⟨he,rfl⟩ := e
        cases he
        obtain ⟨rfl,rfl⟩ := (ih _ _).mp t
        exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .cons ⟨rfl,rfl⟩ ((ih _ _).mpr ⟨rfl,rfl⟩)

/-- With free changes, follow the input word and never pay for a correction. -/
theorem free (p : Option Bool) (xs : List Bool) : Opt (edge 0) p xs 0 := by
  suffices Path (edge 0) p xs xs 0 from ⟨⟨xs,this⟩,fun _ _ _ => Nat.zero_le _⟩
  induction xs generalizing p with
  | nil => exact .nil _
  | cons i xs ih =>
    exact .cons (a := 0) (by simp [edge,fee,miss]) (ih (some i))

/-- Replay the selected instruction streams and charge changes separately.
Only aligned lists are used in the accounting theorem. -/
def work (d : Nat) (p : Option Bool) : List Bool → List Bool → Nat
  | i :: xs, k :: ks => (code k i).length + fee d p k + work d (some k) xs ks
  | _, _ => 0

/-- Reconcile the recurrence with the execution tariff for every legal word.
Even an empty schedule records its initial bank. -/
theorem accounting {d c : Nat} {p : Option Bool} {xs ks : List Bool}
    (h : Path (edge d) p xs ks c) :
    ks.length = xs.length ∧ totalPrice xs c = xs.length + 1 + work d p xs ks := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    unfold edge at e
    simp only [List.length_cons,totalPrice,work,issued] at *
    constructor <;> omega

end Incidence.FeedbackControls.Switching
