module

public import CRT.Representations.Feedback.DiscoveryWork
public import CRT.Representations.Feedback.CliqueBag
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Many common stops and a forced path

There are n+3 roots and as many universal stops, each with a different
payer. One more stop per consecutive pair forces its edge. Every
accepted letter costs one and transmits the starting colour.
-/

@[expose] public section
namespace Incidence.SharedPath
open ChargedRunner ChargedRunner.Cache
variable {n : ℕ}

/-- Ordered roots and also the indices of the common stops. -/
abbrev V (n : ℕ) := Fin (n+3)
/-- Each gap between consecutive roots has a private stop. -/
abbrev Gap (n : ℕ) := Fin (n+2)
/-- A letter names its intended stop. -/
abbrev Letter (n : ℕ) := V n ⊕ Gap n
/-- Roots and absorbing stops are disjoint. -/
abbrev Base (n : ℕ) := V n ⊕ Letter n
/-- Concrete states store one additional bit. -/
abbrev State (n : ℕ) := Base n × Bool

/-- Which letters a root accepts. -/
def accepts (i : V n) : Letter n → Bool
  | .inl _ => true
  | .inr k => decide (i = k.castSucc ∨ i = k.succ)

/-- Terminal states reject every letter. -/
def base (n : ℕ) : ChargedRunner (Base n) (Letter n) (Base n) ℕ where
  see := id
  step x l := match x with
    | .inl i => if accepts i l then some (1,.inr l) else none
    | .inr _ => none

/-- Transmit the bit with the same fee and rejection behaviour. -/
def lift (n : ℕ) : ChargedRunner (State n) (Letter n) (Base n) ℕ where
  see := Prod.fst
  step x l := ((base n).step x.1 l).map fun z => (z.1,(z.2,x.2))

/-- Complete enumeration in path order. -/
def ids (n : ℕ) := List.finRange (n+3)

/-- Enumerate roots, common stops and consecutive stops. -/
def states (n : ℕ) : List (Base n) :=
  (ids n).map Sum.inl ++ (ids n).map (fun i => .inr (.inl i)) ++
    (List.finRange (n+2)).map (fun k => .inr (.inr k))

/-- Both bits are permitted. A true representative costs one at every state. -/
def market (n : ℕ) : Market (V n) (State n) (Base n) where
  project := Prod.fst
  roots := Sum.inl
  states := (states n).flatMap fun x => [(x,false),(x,true)]
  candidates i := [(.inl i,false),(.inl i,true)]
  eligible _ := true
  owner x := match x with
    | .inl i | .inr (.inl i) => i
    | .inr (.inr k) => k.castSucc
  weight x := x.2.toNat

/-- Complete target enumeration for recognition. -/
theorem listed (t : Base n) : t ∈ states n := by
  rcases t with i|i|k <;> simp [states,ids]

/-- Exact incidence, excluding any further multi-step destinations. -/
theorem region (i : V n) (t : Base n) :
    t ∈ (base n).orbit (.inl i) ↔
      t = .inl i ∨ ∃ l, t = .inr l ∧ accepts i l = true := by
  constructor
  · rintro ⟨w,c,h⟩
    rcases w with _|⟨l,w⟩
    · simp [follow] at h; exact .inl h.2.symm
    cases a : accepts i l
    · simp [follow,base,a] at h
    cases w <;> simp [follow,base,a] at h
    exact .inr ⟨l,h.2.symm,a⟩
  rintro (rfl|⟨l,rfl,a⟩)
  · exact self _
  exact ⟨[l],1,by simp [follow,base,a]⟩

/-- All prerequisites for the automatic solver, including the spread payers. -/
theorem ready (n : ℕ) : Ready (lift n) (base n) (market n) (ids n) (states n) := by
  refine ⟨⟨⟨fun _ => rfl,?_⟩,?_,?_,?_,fun _ _ _ _ _ => .inr rfl⟩,
    List.nodup_finRange _,listed⟩
  · rintro ⟨x,b⟩ l
    simp [lift,market,Function.comp_def]
  · rintro ⟨x,b⟩
    exact List.mem_flatMap.mpr ⟨x,listed _,by cases b <;> simp⟩
  · intro i; simp [ids]
  · intro t
    rw [show (market n).roots = Sum.inl by rfl,region]
    rcases t with i|i|k <;> simp [market,accepts]

/-- Two genuine colour choices survive all local tests. -/
theorem constant (n : ℕ) (b : Bool) :
    Allowed (lift n) (base n) (market n) (fun t => (t,b)) := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩,?_⟩
  · intro x l
    cases h : (base n).step x l <;> simp [lift,h]
  intro i; cases b <;> simp [market]

end Incidence.SharedPath
