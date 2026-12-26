module

public import CRT.Representations.Feedback.EarExchange

/-!
# Checking candidate ears

Search the ordered square of the current enumeration. One failed
non-diagonal test exhibits a label and state blocking the proposal.
The counter measures pairs actually tried, including diagonal skips.
-/

@[expose] public section
namespace Incidence.Ears
variable {I T : Type}

/-- Underlying set of a label enumeration. -/
def labelsOf (xs : List I) : Set I := {x | x ∈ xs}

/-- Leaf-major priority, including self pairs. -/
def pairs (xs : List I) := xs.flatMap fun j => xs.map fun i => (j,i)

/-- Enumeration covers all ordered proposals. -/
theorem in_pairs (xs : List I) (j i : I) :
    (j,i) ∈ pairs xs ↔ j ∈ xs ∧ i ∈ xs := by simp [pairs]

/-- Exact number of allocated proposals in one round. -/
theorem square (xs : List I) : (pairs xs).length = xs.length * xs.length := by
  suffices ∀ ys : List I, (ys.flatMap fun j => xs.map fun i => (j,i)).length =
      ys.length * xs.length from this xs
  intro ys
  induction ys <;> simp_all [Nat.succ_mul,Nat.add_comm]

variable [DecidableEq I] (b : I → T → Bool) (ts : List T)

/-- A concrete shared state missed by a proposed parent, if any. -/
def blocker (xs : List I) (j i : I) :=
  (xs.flatMap fun l => ts.map fun t => (l,t)).find? fun p =>
    decide (p.1 ≠ j) && b p.1 p.2 && b j p.2 && !b i p.2

/-- A diagonal entry is never a removal. -/
def accepts (xs : List I) (p : I × I) :=
  decide (p.1 ≠ p.2) && (blocker b ts xs p.1 p.2).isNone

/-- First accepted proposal and number of attempted proposals. -/
def seek (test : I × I → Bool) : List (I × I) → Option (I × I) × ℕ
  | [] => (none,0)
  | p::ps => if test p then (some p,1) else
    let z := seek test ps
    (z.1,z.2+1)

omit [DecidableEq I] in
/-- No retry within a round. -/
theorem seek_spec (test : I × I → Bool) (ps : List (I × I)) :
    (seek test ps).2 ≤ ps.length ∧
    match (seek test ps).1 with
    | none => ∀ p ∈ ps, test p ≠ true
    | some p => p ∈ ps ∧ test p = true := by
  induction ps with
  | nil => simp [seek]
  | cons p ps ih =>
    rw [seek]
    split
    · simp_all
    cases h : (seek test ps).1 <;> simp_all

variable {R : I → Set T} (full : ∀ t, t ∈ ts) (ok : ∀ i t, b i t = true ↔ t ∈ R i)
include full ok

/-- Absence of a blocker is exactly the ear condition. -/
theorem clear (xs : List I) (j i : I) :
    blocker b ts xs j i = none ↔ Ear R (labelsOf xs) j i := by
  simp only [blocker,List.find?_eq_none,List.mem_flatMap,List.mem_map,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ok,
    Ear,labelsOf,Set.mem_ofPred_eq]
  constructor
  · intro h l m n t u v
    by_contra bad
    exact h (l,t) ⟨l,m,t,full t,rfl⟩ ⟨⟨⟨n,u⟩,v⟩,fun e => bad ((ok i t).mp e)⟩
  · rintro h _ ⟨l,m,t,_,rfl⟩ ⟨⟨⟨n,u⟩,v⟩,bad⟩
    exact bad ((ok i t).mpr (h l m n t u v))

/-- Successful proposals have the specified semantic meaning. -/
theorem accept_iff (xs : List I) (j i : I) :
    accepts b ts xs (j,i) = true ↔ j ≠ i ∧ Ear R (labelsOf xs) j i := by
  simp [accepts,clear b ts full ok]

end Incidence.Ears
