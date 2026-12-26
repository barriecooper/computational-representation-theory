module

public import CRT.Representations.Feedback.RingFan
public import Mathlib.Data.Fintype.Prod

/-!
# Realising binary twists on charged runners

A false tag denotes a root, a true tag a terminal. The left letter
preserves colour, the right toggles it according to the local twist.
Each accepted step costs one. Both letters reject at every terminal.
-/

@[expose] public section
namespace Incidence.RingFan
open ChargedRunner ChargedRunner.Cache
variable {n : ℕ}

/-- Root or terminal, paired with its cyclic index. -/
abbrev Base (n : ℕ) := V n × Bool
/-- An implementation remembers a colour at each location. -/
abbrev State (n : ℕ) := Base n × Bool

/-- The base runner has two outgoing letters at each root. -/
def base (n : ℕ) : ChargedRunner (Base n) Bool (Base n) ℕ where
  see := id
  step x l := if x.2 then none else some (1,(if l then nextV x.1 else x.1,true))

/-- The implementation charges the same fee and retains the transported colour. -/
def lift (n : ℕ) (tw : ℕ → Bool) : ChargedRunner (State n) Bool (Base n) ℕ where
  see := Prod.fst
  step x l := if x.1.2 then none else
    some (1,((if l then nextV x.1.1 else x.1.1,true),
      if l then x.2 ^^ tw x.1.1.val else x.2))

/-- Explicit enumeration for both the cache and the ring variables. -/
def ids (n : ℕ) := List.finRange (n+3)

/-- Both colours are allowed. Only true roots carry a storage charge. -/
def market (n : ℕ) : Market (V n) (State n) (Base n) where
  project := Prod.fst
  eligible _ := true
  roots i := (i,false)
  candidates i := [((i,false),false),((i,false),true)]
  states := (ids n).flatMap fun i =>
    [((i,false),false),((i,false),true),((i,true),false),((i,true),true)]
  owner := Prod.fst
  weight x := if x.1.2 then 0 else if x.2 then 1 else 0

/-- Exact projection including fees and terminal rejection. -/
theorem projection (n : ℕ) (tw : ℕ → Bool) :
    (lift n tw).Hom (base n) (market n).project := by
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨⟨i,b⟩,z⟩ l
  cases b <;> rfl

/-- No root can reach beyond its two adjacent terminals. -/
theorem region (i : V n) (t : Base n) (h : t ∈ (base n).orbit (i,false)) :
    t = (i,false) ∨ t = (i,true) ∨ t = (nextV i,true) := by
  obtain ⟨w,c,e⟩ := h
  cases w with
  | nil => simp [follow] at e; exact .inl e.2.symm
  | cons l w =>
    cases w with
    | nil => cases l <;> simp [follow,base] at e <;> simp [← e.2]
    | cons => simp [follow,base] at e

/-- Distinct roots have distinct right terminals. -/
theorem successor_inj {i j : V n} (e : nextV i = nextV j) : i = j := by
  unfold nextV at e
  split at e <;> split at e <;> simp only [Fin.ext_iff,Fin.val_zero] at e <;>
    apply Fin.ext <;> omega

/-- Exactly the required coverage hypotheses for the cache. No distant
interaction needs checking even though the overlap graph is cyclic. -/
theorem safe (n : ℕ) (tw : ℕ → Bool) :
    Safe (lift n tw) (base n) (market n) (ids n) adjacent := by
  refine ⟨projection _ _,?_,?_,?_,?_⟩
  · rintro ⟨⟨i,b⟩,z⟩
    refine List.mem_flatMap.mpr ⟨i,by simp [ids],?_⟩
    cases b <;> cases z <;> simp
  · intro i; simp [ids]
  · rintro ⟨i,b⟩
    cases b
    · exact (base n).self _
    exact ⟨[false],1,rfl⟩
  intro i j t u v
  rw [adjacent,decide_eq_true_eq]
  have a := region i t u
  have b := region j t v
  have z : nextV i = nextV j → i = j := successor_inj
  grind

/-- Executable fan purchase with the actual filtered candidate cache. -/
def purchase (n : ℕ) (tw : ℕ → Bool) :=
  buy (lift n tw) (market n) (ids n) adjacent (fan n)

/-- Width-two work bounds on the actual cached rows. -/
theorem linear (n : ℕ) (tw : ℕ → Bool) :
    let p := problem (lift n tw) (market n) (ids n) adjacent
    Bags.generatedCount p (fan n) (path n n) ≤ (n+1)*8 ∧
    (Join.run (Bags.input p (fan n)) (path n n)).2 ≤ n*64 :=
  fan_work _ rfl (fun i => (size (safe n tw) i).trans (by simp [market]))

/-- The returned section attains the original storage optimum. -/
theorem result (tw : ℕ → Bool) {g : Base n → State n} {m : ℕ}
    (h : purchase n tw = some (g,m)) :
    Allowed (lift n tw) (base n) (market n) g ∧ m = ∑ t, (market n).weight (g t) ∧
      ∀ z, Allowed (lift n tw) (base n) (market n) z → m ≤ ∑ t, (market n).weight (z t) :=
  bought (safe n tw) (valid _ rfl) h

/-- Failure of this executable solver is exact. -/
theorem refusal (n : ℕ) (tw : ℕ → Bool) :
    purchase n tw = none ↔ ¬ ∃ g, Allowed (lift n tw) (base n) (market n) g :=
  declined (safe n tw) (valid _ rfl)

end Incidence.RingFan
