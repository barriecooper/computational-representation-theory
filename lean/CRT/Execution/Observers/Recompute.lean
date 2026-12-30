module

public import CRT.Execution.Observers.Frontier
public import CRT.Foundations.DAG.Transport
public import Mathlib.Data.Finset.Powerset

/-! # Pending histories and charged recomputation

Use `Replay.valid` to check an instruction list and `Replay.high` to
measure its allocation peak. A deleted vertex may be computed again.
-/

@[expose] public section

namespace Incidence.RootedPorts
open Instrumentation
variable {V : Type} [DecidableEq V] (P : RootedPorts V)

/-- A partial once-only run indexed by both pending sets. -/
inductive History : Finset V → List V → Finset V → Prop where
  | nil {r} : History r [] r
  | cons {r v xs t} (mem : v ∈ r) (ok : P.ready r v = true)
      (tail : History (r.erase v) xs t) : History r (v :: xs) t

variable {P} {s r t : Finset V} {xs : List V}

theorem History.continue_iff (h : P.History r xs t) (ys : List V) :
    P.Legal r (xs ++ ys) ↔ P.Legal t ys := by
  induction h with
  | nil => simp
  | cons m ok _ ih =>
    constructor
    · intro l
      cases l with
      | cons _ _ l => exact ih.mp l
    exact fun l => .cons m ok (ih.mpr l)

theorem History.future (h : P.History r xs t) (s : Finset V) (ys : List V) :
    P.events s r (xs ++ ys) = P.events s r xs ++ P.events s t ys ∧
    P.peak s r (xs ++ ys) = max (P.peak s r xs) (P.peak s t ys) := by
  induction h with
  | nil => simp [events,peak]
  | cons _ _ _ ih => simp [events,peak,ih.1,ih.2,max_assoc]

namespace Replay

variable (P)

/-- Each instruction computes a fresh value, then deletes any subset
of nonoutputs. The post-state records the deletion choice explicitly. -/
def allowed (s a : Finset V) (v : V) (c : Finset V) : Bool :=
  decide (v ∈ s ∧ v ∉ a ∧ (∀ i, P.operand v i ∈ a) ∧ c ⊆ insert v a ∧
    ∀ j, P.output j ∈ insert v a → P.output j ∈ c)

/-- A list of computations. Each pair names a vertex and the bank
to keep after computing it. List length charges recomputations too. -/
abbrev Plan (V : Type) := List (V × Finset V)

/-- Check every step against the allowed vertices and current bank.
The first bank is supplied for free and the last must match exactly. -/
def valid (s : Finset V) : Finset V → Plan V → Finset V → Bool
  | a, [], t => decide (a = t)
  | a, (v,c)::xs, t => allowed P s a v c && valid s c xs t

/-- Largest number of live values just after allocation, before any
deletion. With no instructions there is no allocation peak. -/
def high : Finset V → Plan V → Nat
  | _, [] => 0
  | a, (_,c)::xs => max (a.card+1) (high c xs)

def log : Finset V → Plan V → List Allocation
  | _, [] => []
  | a, (_,c)::xs => .alloc 1 :: .release (a.card+1-c.card) :: log c xs

variable {P} {a : Finset V} {us : Plan V}

theorem observed (h : valid P s a us t = true) (b : Nat) :
    (log a us).foldl LiveUsage.tick (some ⟨a.card,b⟩) =
      some ⟨t.card,max b (high a us)⟩ := by
  induction us generalizing a b with
  | nil =>
    simp [valid] at h
    simp [h,log,high]
  | cons u us ih =>
    obtain ⟨v,c⟩ := u
    simp only [valid,Bool.and_eq_true,allowed,decide_eq_true_eq] at h
    have bound := (Finset.card_le_card h.1.2.2.2.1).trans (Finset.card_insert_le _ _)
    have tick : LiveUsage.tick (LiveUsage.tick (some ⟨a.card,b⟩) (.alloc 1))
        (.release (a.card+1-c.card)) = some ⟨c.card,max b (a.card+1)⟩ := by
      simp [LiveUsage.tick,Nat.sub_sub_self bound]
      omega
    rw [log,List.foldl_cons,List.foldl_cons,tick,ih h.2,high,max_assoc]

/-- All states reachable in at most n charged computations at budget b. -/
def reach (P : RootedPorts V) (s : Finset V) (b : Nat) : Nat → Finset (Finset V)
  | 0 => {∅}
  | n+1 =>
    let old := reach P s b n
    old ∪ old.biUnion fun a => s.biUnion fun v =>
      (insert v a).powerset.filter fun c => a.card+1 ≤ b ∧ allowed P s a v c = true

theorem snoc (v : V) (c : Finset V) :
    valid P s a (us ++ [(v,c)]) t = true ↔
    ∃ d, valid P s a us d = true ∧ allowed P s d v c = true ∧ c = t := by
  induction us generalizing a with
  | nil => simp [valid]
  | cons u us ih =>
    obtain ⟨w,e⟩ := u
    simp only [List.cons_append,valid,Bool.and_eq_true,ih]
    grind

theorem high_snoc (h : valid P s a us t = true) (v : V) (c : Finset V) :
    high a (us ++ [(v,c)]) = max (high a us) (t.card+1) := by
  induction us generalizing a with
  | nil =>
    simp [valid] at h
    simp [high,h]
  | cons u us ih =>
    obtain ⟨w,e⟩ := u
    simp only [valid,Bool.and_eq_true] at h
    simp [high,ih h.2,max_assoc]

theorem reach_iff (P : RootedPorts V) (s : Finset V) (b n : Nat) (t : Finset V) :
    t ∈ reach P s b n ↔
      ∃ us, valid P s ∅ us t = true ∧ us.length ≤ n ∧ high ∅ us ≤ b := by
  induction n generalizing t with
  | zero => simp [reach,valid,high]; exact eq_comm
  | succ n ih =>
    simp only [reach,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_powerset,ih]
    constructor
    · rintro (⟨us,h,l,k⟩|⟨a,⟨us,h,l,k⟩,v,_,_,bound,ok⟩)
      · exact ⟨us,h,by omega,k⟩
      exact ⟨us ++ [(v,t)],(snoc v t).mpr ⟨a,h,ok,rfl⟩,by simp [l],
        by rw [high_snoc h]; exact max_le k bound⟩
    rintro ⟨us,h,l,k⟩
    cases us using List.reverseRecOn with
    | nil => exact .inl ⟨[],h,Nat.zero_le _,k⟩
    | append_singleton us u =>
      obtain ⟨v,c⟩ := u
      obtain ⟨a,ha,ok,rfl⟩ := (snoc v c).mp h
      rw [high_snoc ha,max_le_iff] at k
      simp at l
      have step := of_decide_eq_true ok
      exact .inr ⟨a,⟨us,ha,l,k.1⟩,v,step.1,step.2.2.2.1,k.2,ok⟩

variable (P s) (b : Nat)

theorem bounded (n : Nat) : reach P s b n ⊆ s.powerset := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    intro c h
    simp only [reach,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_powerset] at h
    rcases h with h|⟨a,ha,v,hv,sub,_⟩
    · exact ih h
    exact Finset.mem_powerset.mpr (sub.trans
      (Finset.insert_subset hv (Finset.mem_powerset.mp (ih ha))))

theorem increasing (n : Nat) : reach P s b n ⊆ reach P s b (n+1) := by
  rw [reach]
  exact Finset.subset_union_left

theorem stable (n : Nat) :
    reach P s b (n+1) = reach P s b n ∨ n < (reach P s b n).card := by
  induction n with
  | zero => right; simp [reach]
  | succ n ih =>
    rcases ih with e|lt
    · left
      conv => lhs; rw [reach,e]
      exact (reach.eq_2 P s b n).symm
    by_cases h : reach P s b (n+1) = reach P s b n
    · left
      conv => lhs; rw [reach,h]
      exact (reach.eq_2 P s b n).symm
    right
    exact lt_of_le_of_lt lt (Finset.card_lt_card
      ⟨increasing P s b n,fun k => h (Finset.Subset.antisymm k (increasing P s b n))⟩)

/-- State bound only. The executable expansion can revisit old states. -/
theorem cutoff (n : Nat) : reach P s b n ⊆ reach P s b (2^s.card) := by
  induction n with
  | zero =>
    exact monotone_nat_of_le_succ (f := reach P s b) (increasing P s b) (Nat.zero_le _)
  | succ n ih =>
    by_cases h : n < 2^s.card
    · exact monotone_nat_of_le_succ (f := reach P s b) (increasing P s b) h
    rcases stable P s b n with e|lt
    · rw [e]; exact ih
    exact False.elim (h (lt_of_lt_of_le lt (by
      simpa using Finset.card_le_card (bounded P s b n))))

theorem complete (t : Finset V) :
    t ∈ reach P s b (2^s.card) ↔ ∃ us, valid P s ∅ us t = true ∧ high ∅ us ≤ b := by
  constructor
  · intro h
    obtain ⟨us,l,_,k⟩ := (reach_iff _ _ _ _ _).mp h
    exact ⟨us,l,k⟩
  rintro ⟨us,l,k⟩
  exact cutoff P s b us.length ((reach_iff _ _ _ _ _).mpr ⟨us,l,le_rfl,k⟩)

variable {P s}

theorem embed (cl : P.Closed s) (l : P.Legal r xs) (sub : r ⊆ s) :
    ∃ us, valid P s (P.live s r) us (P.live s ∅) = true ∧
      us.map Prod.fst = xs ∧ high (P.live s r) us = P.peak s r xs := by
  induction l with
  | nil => exact ⟨[],by simp [valid],rfl,rfl⟩
  | @cons r v xs m ok _ ih =>
    obtain ⟨us,h,e,k⟩ := ih ((Finset.erase_subset _ _).trans sub)
    refine ⟨(v,P.live s (r.erase v))::us,?_,by simp [e],by rw [high,k,peak]⟩
    rw [valid,Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨sub m,fun hv => (Finset.mem_filter.mp hv).2.1 m,
      fun i => P.inputs_live cl m sub ok (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),
      P.live_step s r v,?_⟩,h⟩
    intro j hj
    refine Finset.mem_filter.mpr ⟨cl.1 j,?_,.inl ⟨j,rfl⟩⟩
    intro he
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp he
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hj).resolve_left ne)).2.1 mem

theorem once (cl : P.Closed s) (h : P.fits s b = true) :
    Finset.univ.image P.output ∈ reach P s b s.card := by
  obtain ⟨xs,l,k⟩ := (P.fits_iff s b).mp h
  obtain ⟨us,ok,e,cost⟩ := embed cl l (Finset.Subset.refl _)
  have start : P.live s s = ∅ := by ext; simp [live]; grind
  rw [start,P.live_final cl] at ok
  rw [start] at cost
  refine (reach_iff _ _ _ _ _).mpr ⟨us,ok,?_,cost.le.trans k⟩
  have len := congrArg List.length e
  rw [List.length_map] at len
  rw [len,← List.toFinset_card_of_nodup l.cover.2,l.cover.1]

variable {W : Type} [DecidableEq W] {Q : RootedPorts W} (f : P.Substitution Q)

def project (us : Plan V) : Plan W :=
  us.map fun u => (f.vertex u.1,u.2.image f.vertex)

/-- Project only if each target is fresh and coarse output values survive
the chosen deletions, even when an internal vertex maps to an output. -/
def safe : Finset V → Plan V → Prop
  | _, [] => True
  | a, (v,c)::us => f.vertex v ∉ a.image f.vertex ∧
    (∀ j, Q.output j ∈ insert (f.vertex v) (a.image f.vertex) →
      Q.output j ∈ c.image f.vertex) ∧ safe c us

theorem simulate (h : valid P s a us t = true) (ok : safe f a us) :
    valid Q (s.image f.vertex) (a.image f.vertex) (project f us) (t.image f.vertex) = true ∧
    high (a.image f.vertex) (project f us) ≤ high a us := by
  induction us generalizing a with
  | nil =>
    simp [valid] at h
    simp [project,valid,h,high]
  | cons u us ih =>
    obtain ⟨v,c⟩ := u
    rw [safe] at ok
    simp only [valid,Bool.and_eq_true,allowed,decide_eq_true_eq] at h
    obtain ⟨l,k⟩ := ih h.2 ok.2.2
    change valid _ _ _ ((f.vertex v,c.image f.vertex)::project f us) _ = true ∧
      high _ ((f.vertex v,c.image f.vertex)::project f us) ≤ _
    rw [valid,Bool.and_eq_true,high,high]
    refine ⟨⟨decide_eq_true ⟨Finset.mem_image_of_mem _ h.1.1,ok.1,?_,?_,ok.2.1⟩,l⟩,
      max_le_max (Nat.add_le_add_right Finset.card_image_le _) k⟩
    · intro j
      obtain ⟨i,rfl⟩ := (finCongr (f.arity v)).surjective j
      change Q.operand _ (Fin.cast (f.arity v) i) ∈ _
      rw [f.operand]
      exact Finset.mem_image_of_mem _ (h.1.2.2.1 i)
    · rw [← Finset.image_insert]
      exact Finset.image_mono _ h.1.2.2.2.1

end Replay
end Incidence.RootedPorts
