module

public import CRT.Representations.Feedback.Replacement

/-!
# Offline dynamic programming with switching costs

An edge licenses one input, incoming runner, new runner and natural charge.
No edge means prohibition. Put additional memory in the runner if necessary.
Use `bellman` to reduce an optimum to one legal instruction and an optimal
tail. For example, allow just the old runner to model persistence, or
ignore it for free dispatch. `split` assigns the seam switch to the suffix.
-/

@[expose] public section

namespace Incidence.TimeExpansion.PricedPath

open Replacement

variable {I K : Type*} (edge : I → Option K → K → Nat → Prop)

/-- Complete schedule with its accumulated variable price. None means free
initial selection when the edge tariff permits it. -/
inductive Path : Option K → List I → List K → Nat → Prop where
  /-- No tick issues no instruction and leaves the incoming runner intact. -/
  | nil (p) : Path p [] [] 0
  /-- Record the chosen runner and pay this edge before continuing. -/
  | cons {i p k a xs ks b} : edge i p k a → Path (some k) xs ks b →
      Path p (i :: xs) (k :: ks) (a + b)

/-- Installed runner after a possibly empty word. -/
def exitState (p : Option K) : List K → Option K
  | [] => p
  | k :: ks => exitState (some k) ks

/-- Join schedules without resetting the default at the seam. -/
theorem join {p : Option K} {xs ys : List I} {ks ls : List K} {a b : Nat}
    (h : Path edge p xs ks a) (g : Path edge (exitState p ks) ys ls b) :
    Path edge p (xs ++ ys) (ks ++ ls) (a + b) := by
  induction h with
  | nil => simpa [exitState] using g
  | cons e _ ih =>
    rw [Nat.add_assoc]
    exact .cons e (ih g)

/-- Restrict an arbitrary run. The first suffix edge sees the last prefix
runner even if the suffix would be cheaper with a fresh start. -/
theorem split (xs ys : List I) {p : Option K} {word : List K} {n : Nat}
    (h : Path edge p (xs ++ ys) word n) :
    ∃ ks ls a b, word = ks ++ ls ∧ n = a + b ∧ Path edge p xs ks a ∧
      Path edge (exitState p ks) ys ls b := by
  induction xs generalizing p word n with
  | nil => exact ⟨[],word,0,n,rfl,(Nat.zero_add _).symm,.nil _,h⟩
  | cons i xs ih =>
    cases h with
    | @cons _ _ k c _ _ _ e t =>
      obtain ⟨ks,ls,a,b,rfl,rfl,u,v⟩ := ih t
      exact ⟨k::ks,ls,c+a,b,rfl,(Nat.add_assoc ..).symm,.cons e u,v⟩

/-- Attainment includes the whole word, not just a numeric lower bound. -/
def Opt (p : Option K) (xs : List I) (n : Nat) : Prop :=
  (∃ ks, Path edge p xs ks n) ∧ ∀ ks c, Path edge p xs ks c → n ≤ c

/-- Even with missing transitions, every feasible finite request has an optimum. -/
theorem exists_opt {p : Option K} {xs : List I} {ks : List K} {c : Nat}
    (h : Path edge p xs ks c) : ∃ n, Opt edge p xs n := by
  obtain ⟨n,⟨b,hw,rfl⟩,lo⟩ := attain (ok := fun b => ∃ w, Path edge p xs w b)
    id ⟨c,ks,h⟩
  exact ⟨_,hw,fun w a ha => lo a ⟨w,ha⟩⟩

/-- Empty horizon has zero variable charge, even from a blocked state. -/
theorem empty (p : Option K) : Opt edge p [] 0 :=
  ⟨⟨[],.nil _⟩,fun _ _ _ => Nat.zero_le _⟩

/-- Exact Bellman recurrence. Minimise only over available edges whose
tails are feasible. The reverse proof prepends the selected runner. -/
theorem bellman (p : Option K) (i : I) (xs : List I) (n : Nat) :
    Opt edge p (i :: xs) n ↔
    Best (fun c => ∃ k a b, edge i p k a ∧ Opt edge (some k) xs b ∧ c = a + b) id n := by
  constructor
  · rintro ⟨⟨w,h⟩,lo⟩
    cases h with
    | @cons _ _ k a _ ks b e t =>
      refine ⟨⟨_,⟨k,a,b,e,⟨⟨ks,t⟩,?_⟩,rfl⟩,rfl⟩,?_⟩
      · intro l d g
        exact Nat.le_of_add_le_add_left (lo _ _ (.cons e g))
      · rintro _ ⟨j,u,v,f,⟨⟨l,g⟩,_⟩,rfl⟩
        exact lo _ _ (.cons f g)
  · rintro ⟨⟨_,⟨k,a,b,e,⟨⟨ks,t⟩,_⟩,rfl⟩,rfl⟩,lo⟩
    refine ⟨⟨_,.cons e t⟩,?_⟩
    intro w c h
    cases h with
    | @cons _ _ j u _ l v f g =>
      obtain ⟨d,hd⟩ := exists_opt edge g
      exact (lo _ ⟨j,u,d,f,hd,rfl⟩).trans (Nat.add_le_add_left (hd.2 l v g) u)

end Incidence.TimeExpansion.PricedPath
