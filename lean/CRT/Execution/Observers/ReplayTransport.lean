module

public import CRT.Execution.Observers.Recompute

/-! # Free deletion, skipped allocations and fold transport -/

@[expose] public section

namespace Incidence.RootedPorts.Replay

variable {V W : Type} [DecidableEq V] [DecidableEq W] (P : RootedPorts V)
  (s : Finset V) (b : ℕ)

/-- Separate moves with exact work. Deletion can remove any subset of
nonoutputs, including the empty set. Allocation tests the pre-release peak. -/
inductive Run : Finset V → Finset V → ℕ → Prop where
  | start (a) : Run a a 0
  | compute {a c k v} (prev : Run a c k) (mem : v ∈ s) (fresh : v ∉ c)
      (inputs : ∀ i, P.operand v i ∈ c) (bound : c.card+1 ≤ b) :
      Run a (insert v c) (k+1)
  | drop {a c d k} (prev : Run a c k) (sub : d ⊆ c)
      (keep : ∀ j, P.output j ∈ c → P.output j ∈ d) : Run a d k

variable {P s b} {a c d t : Finset V} {u : Plan V} {k : ℕ}

theorem separate (h : valid P s a u t = true) (bound : high a u ≤ b) :
    Run P s b a t u.length := by
  induction u using List.reverseRecOn generalizing t with
  | nil =>
    simp [valid] at h
    subst t
    exact .start _
  | append_singleton u x ih =>
    obtain ⟨v,d⟩ := x
    obtain ⟨c,hc,ok,rfl⟩ := (snoc v d).mp h
    rw [high_snoc hc,max_le_iff] at bound
    obtain ⟨mem,fresh,inputs,sub,keep⟩ := of_decide_eq_true ok
    rw [List.length_append]
    exact .drop (.compute (ih hc bound.1) mem fresh inputs bound.2) sub keep

theorem group (h : Run P s b a t k) (init : a = ∅) :
    ∃ u, valid P s a u t = true ∧ high a u ≤ b ∧ u.length = k := by
  induction h with
  | start => exact ⟨[],by simp [valid],Nat.zero_le _,rfl⟩
  | @compute c k v _ mem fresh inputs bound ih =>
    obtain ⟨u,h,l,rfl⟩ := ih
    refine ⟨u ++ [(v,insert v c)],(snoc _ _).mpr ⟨_,h,?_,rfl⟩,?_,by simp⟩
    · exact decide_eq_true ⟨mem,fresh,inputs,Finset.Subset.refl _,fun _ e => e⟩
    rw [high_snoc h]
    exact max_le l bound
  | @drop c d k _ sub keep ih =>
    obtain ⟨u,h,l,rfl⟩ := ih
    cases u using List.reverseRecOn with
    | nil =>
      simp [valid,init] at h
      subst c
      have e := Finset.subset_empty.mp sub
      exact ⟨[],by simp [valid,init,e],l,rfl⟩
    | append_singleton u x =>
      obtain ⟨v,t⟩ := x
      obtain ⟨r,hr,ok,rfl⟩ := (snoc v t).mp h
      obtain ⟨m,f,i,sr,o⟩ := of_decide_eq_true ok
      refine ⟨u ++ [(v,d)],(snoc _ _).mpr ⟨_,hr,?_,rfl⟩,?_,by simp⟩
      · exact decide_eq_true ⟨m,f,i,sub.trans sr,fun j e => keep j (o j e)⟩
      rw [high_snoc hr] at l ⊢; assumption

variable {Q : RootedPorts W} (f : P.Substitution Q)

/-- A deletion may not discard the last representative of an already
allocated coarse output. No freshness condition on projected steps. -/
def Retains : Finset V → Plan V → Prop
  | _, [] => True
  | a, (v,c)::us =>
    (∀ j, Q.output j ∈ insert (f.vertex v) (a.image f.vertex) →
      Q.output j ∈ c.image f.vertex) ∧ Retains c us

theorem Run.append {r : Finset V} {l : ℕ} (h : Run P s b a c k) (g : Run P s b c r l) :
    Run P s b a r (k+l) := by
  induction g with
  | start => exact h
  | compute _ m fr i e ih => exact .compute ih m fr i e
  | drop _ sub keep ih => exact .drop ih sub keep

theorem skip (h : valid P s a u t = true) (bound : high a u ≤ b)
    (keep : Retains f a u) :
    ∃ k ≤ u.length, Run Q (s.image f.vertex) b (a.image f.vertex) (t.image f.vertex) k := by
  induction u generalizing a with
  | nil =>
    simp [valid] at h
    subst t
    exact ⟨0,le_rfl,.start _⟩
  | cons x xs ih =>
    obtain ⟨v,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    rw [high,max_le_iff] at bound
    rw [Retains] at keep
    obtain ⟨k,l,tail⟩ := ih h.2 bound.2 keep.2
    obtain ⟨mem,_,inputs,sub,_⟩ := of_decide_eq_true h.1
    have step : ∃ n ≤ 1, Run Q (s.image f.vertex) b (a.image f.vertex)
        (insert (f.vertex v) (a.image f.vertex)) n := by
      by_cases present : f.vertex v ∈ a.image f.vertex
      · rw [Finset.insert_eq_of_mem present]
        exact ⟨0,by decide,.start _⟩
      refine ⟨1,le_rfl,.compute (.start _) (Finset.mem_image_of_mem _ mem) present ?_
        ((Nat.add_le_add_right Finset.card_image_le 1).trans bound.1)⟩
      intro j
      obtain ⟨i,rfl⟩ := (finCongr (f.arity v)).surjective j
      change Q.operand _ (Fin.cast (f.arity v) i) ∈ _
      rw [f.operand]
      exact Finset.mem_image_of_mem _ (inputs i)
    obtain ⟨n,le,run⟩ := step
    exact ⟨n+k,by rw [List.length_cons]; omega,
      (run.drop (by rw [← Finset.image_insert]; exact Finset.image_mono _ sub) keep.1).append tail⟩

theorem batch (h : Run P s b a c k) (d : Finset V)
    (mem : d ⊆ s) (fresh : ∀ v ∈ d, v ∉ c)
    (inputs : ∀ v ∈ d, ∀ i, P.operand v i ∈ c)
    (bound : (d ∪ c).card ≤ b) : Run P s b a (d ∪ c) (k+d.card) := by
  induction d using Finset.induction_on with
  | empty => simpa using h
  | @insert v d hv ih =>
    rw [Finset.insert_union] at bound ⊢
    have miss : v ∉ d ∪ c := by simp [hv,fresh v (Finset.mem_insert_self _ _)]
    rw [Finset.card_insert_of_notMem miss] at bound
    rw [Finset.card_insert_of_notMem hv]
    have sub := Finset.subset_insert v d
    have m := Finset.mem_insert_self v d
    exact .compute (ih (sub.trans mem) (fun w e => fresh w (sub e))
      (fun w e => inputs w (sub e)) (by omega)) (mem m) miss
        (fun i => Finset.mem_union_right _ (inputs v m i)) bound

def fibre (s : Finset V) (w : W) := s.filter fun v => f.vertex v = w

def spread (s : Finset V) (r : Finset W) := r.biUnion (fibre f s)

theorem mem_spread (r : Finset W) (x : V) :
    x ∈ spread f s r ↔ x ∈ s ∧ f.vertex x ∈ r := by
  simp [spread,fibre,and_left_comm,and_comm]

/-- Execute every copy of each coarse allocation. Both work and storage
are bounded by the largest selected fibre times the coarse budget. -/
theorem replicate {r t : Finset W} {m : ℕ}
    (cl : P.Closed s) (cap : ∀ w, (fibre f s w).card ≤ m)
    (h : Run Q (s.image f.vertex) b r t k) :
    ∃ l ≤ k*m, Run P s (b*m) (spread f s r) (spread f s t) l := by
  induction h with
  | start => exact ⟨0,Nat.zero_le _,.start _⟩
  | @compute c k w _ _ fresh inputs bound ih =>
    obtain ⟨l,le,run⟩ := ih
    rw [show spread f s (insert w c) = fibre f s w ∪ spread f s c by
      simp [spread]]
    refine ⟨l+(fibre f s w).card,by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add le (cap w),
      batch run _ (Finset.filter_subset _ _) ?_ ?_ ?_⟩
    · intro v hv hv'
      exact fresh ((Finset.mem_filter.mp hv).2 ▸ ((mem_spread f c v).mp hv').2)
    · intro v hv i
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hv
      rw [mem_spread,← f.operand]
      exact ⟨cl.2 _ m i,by subst w; exact inputs _⟩
    · have t := Finset.card_biUnion_le_card_mul c (fibre f s) m (fun i _ => cap i)
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (cap w) t).trans
        (by rw [add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ bound))
  | @drop c d k _ sub keep ih =>
    obtain ⟨l,le,run⟩ := ih
    refine ⟨l,le,run.drop ?_ ?_⟩
    · intro v hv
      rw [mem_spread] at hv ⊢
      exact ⟨hv.1,sub hv.2⟩
    intro j hj
    rw [mem_spread,← f.output] at hj ⊢
    exact ⟨hj.1,keep _ hj.2⟩

theorem continuation (h : valid P s a u t = true) (v : Plan V) :
    valid P s a (u ++ v) d = valid P s t v d ∧
    high a (u ++ v) = max (high a u) (high t v) ∧
    (u ++ v).length = u.length + v.length := by
  induction u generalizing a with
  | nil =>
    simp [valid] at h
    simp [h,high]
  | cons x xs ih =>
    obtain ⟨w,c⟩ := x
    rw [valid,Bool.and_eq_true] at h
    obtain ⟨l,k,_⟩ := ih h.2
    simp [valid,high,h.1,l,k,max_assoc,Nat.add_right_comm]

/-- Final surplus copies can be released. Even an internal copy of a
coarse output is kept until this last deletion in the replicated plan. -/
theorem lift_plan {m : ℕ} {us : Plan W} (cl : P.Closed s)
    (cap : ∀ w, (fibre f s w).card ≤ m)
    (h : valid Q (s.image f.vertex) ∅ us (Finset.univ.image Q.output) = true)
    (bound : high ∅ us ≤ b) :
    ∃ vs, valid P s ∅ vs (Finset.univ.image P.output) = true ∧
      high ∅ vs ≤ b*m ∧ vs.length ≤ us.length*m := by
  obtain ⟨l,le,run⟩ := replicate f cl cap (separate h bound)
  have mem (j) : P.output j ∈ spread f s (Finset.univ.image Q.output) := by
    rw [mem_spread,← f.output]
    exact ⟨cl.1 j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have sub : Finset.univ.image P.output ⊆ spread f s (Finset.univ.image Q.output) := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact mem j
  have start : spread f s ∅ = ∅ := by simp [spread]
  rw [start] at run
  obtain ⟨vs,ok,k,e⟩ := group (run.drop sub
    (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))) rfl
  exact ⟨vs,ok,k,e.le.trans le⟩

end Incidence.RootedPorts.Replay
