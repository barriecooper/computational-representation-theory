module

public import CRT.Execution.Observers.Recompute
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists

/-! # Shortest charged replay by breadth-first exploration -/

@[expose] public section

namespace Incidence.RootedPorts.Replay
variable {V : Type} [LinearOrder V] (P : RootedPorts V) (s : Finset V) (b : ℕ)

abbrev Table (V : Type) := List (Finset V × Plan V)

def lookup (t : Finset V) : Table V → Option (Plan V)
  | [] => none
  | (a,u)::xs => if t = a then some u else lookup t xs

def Seen (xs : Table V) (t : Finset V) := ∃ u, (t,u) ∈ xs

theorem lookup_spec (xs : Table V) (t : Finset V) :
    match lookup t xs with
    | none => ¬ Seen xs t
    | some u => (t,u) ∈ xs := by
  induction xs with
  | nil => simp [lookup,Seen]
  | cons x xs ih =>
    obtain ⟨a,u⟩ := x
    rw [lookup]
    by_cases ht : t = a
    · subst t; simp
    cases h : lookup t xs <;> simp [h,Seen,ht] at ih ⊢ <;> grind

/-- Insert only the first witness for each state. -/
def record : Table V → Table V → Table V
  | xs, [] => xs
  | xs, (a,u)::ys =>
    record (if (lookup a xs).isSome then xs else (a,u)::xs) ys

theorem record_spec (xs ys : Table V) :
    (∀ t, Seen (record xs ys) t ↔ Seen xs t ∨ Seen ys t) ∧
    ∀ x ∈ record xs ys, x ∈ xs ∨ (¬ Seen xs x.1 ∧ x ∈ ys) := by
  induction ys generalizing xs with
  | nil => simp [record,Seen]
  | cons y ys ih =>
    obtain ⟨a,u⟩ := y
    have h := lookup_spec xs a
    rw [record]
    cases e : lookup a xs with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      simp only [e] at h
      obtain ⟨k,l⟩ := ih ((a,u)::xs)
      constructor
      · intro t; rw [k]; simp [Seen]; grind
      intro x hx
      specialize l x hx
      simp at l ⊢
      grind [Seen]
    | some v =>
      simp only [e] at h
      simp only [Option.isSome_some,↓reduceIte]
      obtain ⟨k,l⟩ := ih xs
      constructor
      · intro t; rw [k]; simp [Seen]; grind
      intro x hx
      exact (l x hx).imp_right (fun m => ⟨m.1,List.mem_cons_of_mem _ m.2⟩)

def choices (a : Finset V) (v : V) :=
  if v ∉ a ∧ (∀ i, P.operand v i ∈ a) then
    (((insert v a).sort (· ≤ ·)).sublists.map List.toFinset).filter (allowed P s a v)
  else []

theorem choices_iff (a c : Finset V) (v : V) :
    c ∈ choices P s a v ↔ allowed P s a v c = true := by
  unfold choices
  split
  case isFalse neg =>
    simp only [List.not_mem_nil,false_iff]
    exact fun ok => neg ⟨(of_decide_eq_true ok).2.1,(of_decide_eq_true ok).2.2.1⟩
  rw [List.mem_filter]
  apply and_iff_right_of_imp
  intro ok
  have sub := (of_decide_eq_true ok).2.2.2.1
  refine List.mem_map.mpr ⟨((insert v a).sort (· ≤ ·)).filter (· ∈ c),
    List.mem_sublists.mpr (List.filter_sublist ..),?_⟩
  ext i
  simp
  exact fun h => Finset.mem_insert.mp (sub h)

def expand (n : ℕ) (xs : Table V) : Table V :=
  xs.flatMap fun x =>
    if x.2.length = n ∧ x.1.card+1 ≤ b then
      (s.sort (· ≤ ·)).flatMap fun v =>
        (choices P s x.1 v).map fun c => (c,x.2 ++ [(v,c)])
    else []

theorem expand_iff (n : ℕ) (xs : Table V) (c : Finset V) (u : Plan V) :
    (c,u) ∈ expand P s b n xs ↔ ∃ a w v, (a,w) ∈ xs ∧ w.length = n ∧
      a.card+1 ≤ b ∧ allowed P s a v c = true ∧ w ++ [(v,c)] = u := by
  simp only [expand,List.mem_flatMap,Prod.exists]
  constructor
  · rintro ⟨a,w,h,e⟩
    split at e
    · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp e
      obtain ⟨t,m,eq⟩ := List.mem_map.mp k
      cases eq
      exact ⟨a,w,v,h,by tauto,by tauto,(choices_iff _ _ _ _ _).mp m,rfl⟩
    simp at e
  rintro ⟨a,w,v,h,l,k,ok,rfl⟩
  refine ⟨a,w,h,?_⟩
  rw [ite_eq_left (show w.length = n ∧ a.card+1 ≤ b from ⟨l,k⟩)]
  exact List.mem_flatMap.mpr ⟨v,by simpa using (of_decide_eq_true ok).1,
    List.mem_map.mpr ⟨c,(choices_iff _ _ _ _ _).mpr ok,rfl⟩⟩

def table : ℕ → Table V
  | 0 => [(∅,[])]
  | n+1 =>
    let xs := table n
    record xs (expand P s b n xs)

def Feasible (t : Finset V) (u : Plan V) :=
  valid P s ∅ u t = true ∧ high ∅ u ≤ b

def Correct (n : ℕ) (xs : Table V) :=
  (∀ t u, (t,u) ∈ xs → Feasible P s b t u ∧ u.length ≤ n ∧
    ∀ v, Feasible P s b t v → u.length ≤ v.length) ∧
  (∀ t, Seen xs t ↔ t ∈ reach P s b n)

theorem advance_correct {n : ℕ} {xs : Table V} (h : Correct P s b n xs) :
    Correct P s b (n+1) (record xs (expand P s b n xs)) := by
  have sound (t u) (k : (t,u) ∈ record xs (expand P s b n xs)) :
      Feasible P s b t u ∧ u.length ≤ n+1 ∧ ∀ v, Feasible P s b t v → u.length ≤ v.length := by
    rcases (record_spec _ _).2 _ k with old|⟨fresh,new⟩
    · obtain ⟨f,l,m⟩ := h.1 _ _ old
      exact ⟨f,l.trans (Nat.le_succ _),m⟩
    obtain ⟨a,w,v,mem,l,bound,ok,rfl⟩ := (expand_iff _ _ _ _ _ _ _).mp new
    obtain ⟨⟨validW,highW⟩,_,_⟩ := h.1 _ _ mem
    refine ⟨⟨(snoc _ _).mpr ⟨a,validW,ok,rfl⟩,by rw [high_snoc validW]; exact max_le highW bound⟩,
      by simp [l],?_⟩
    intro y fy
    simp only [List.length_append,List.length_cons,List.length_nil,l]
    by_contra! short
    exact fresh ((h.2 t).mpr ((reach_iff _ _ _ _ _).mpr ⟨y,fy.1,by omega,fy.2⟩))
  refine ⟨sound,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨u,m⟩
    obtain ⟨⟨a,c⟩,l,_⟩ := sound t u m
    exact (reach_iff _ _ _ _ _).mpr ⟨u,a,l,c⟩
  rw [(record_spec _ _).1]
  simp only [reach,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter]
  rintro (old|⟨a,ha,v,_,_,bound,ok⟩)
  · exact .inl ((h.2 t).mpr old)
  obtain ⟨u,m⟩ := (h.2 a).mpr ha
  obtain ⟨⟨validU,highU⟩,l,_⟩ := h.1 _ _ m
  rcases l.eq_or_lt with e|lt
  · exact .inr ⟨_,(expand_iff _ _ _ _ _ _ _).mpr ⟨a,u,v,m,e,bound,ok,rfl⟩⟩
  exact .inl ((h.2 t).mpr ((reach_iff _ _ _ _ _).mpr
    ⟨u ++ [(v,t)],(snoc _ _).mpr ⟨a,validU,ok,rfl⟩,by simpa using lt,
      by rw [high_snoc validU]; exact max_le highU bound⟩))

theorem correct (n : ℕ) : Correct P s b n (table P s b n) := by
  induction n with
  | zero =>
    constructor
    · intro t u h
      simp [table] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Feasible,valid,high]
    simp [Seen,table,reach]
  | succ n ih => exact advance_correct P s b ih

theorem unique_keys (xs ys : Table V) (h : (xs.map Prod.fst).Nodup) :
    ((record xs ys).map Prod.fst).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    obtain ⟨a,u⟩ := y
    rw [record]
    apply ih
    split
    · exact h
    rename_i miss
    have k := lookup_spec xs a
    cases e : lookup a xs with
    | some v => simp [e] at miss
    | none =>
      rw [e] at k
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,h⟩
      intro m
      obtain ⟨⟨t,v⟩,mem,rfl⟩ := List.mem_map.mp m
      exact k ⟨v,mem⟩

theorem table_size (n : ℕ) :
    (table P s b n).length = (reach P s b n).card := by
  have unique : ((table P s b n).map Prod.fst).Nodup := by
    induction n with
    | zero => simp [table]
    | succ n ih => exact unique_keys _ _ ih
  have e : ((table P s b n).map Prod.fst).toFinset = reach P s b n := by
    ext t
    rw [← (correct P s b n).2]
    simp [Seen]
  rw [← e,List.toFinset_card_of_nodup unique,List.length_map]

theorem saturated (n : ℕ) (e : reach P s b (n+1) = reach P s b n) (k : ℕ) :
    reach P s b (n+k) = reach P s b n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,reach,ih]
    exact e

/-- Stop at the first goal, a fixed point or the work bound. -/
def search (t : Finset V) : ℕ → ℕ → Table V → Option (Plan V)
  | 0, _, xs => lookup t xs
  | k+1, n, xs =>
    match lookup t xs with
    | some u => some u
    | none =>
      let next := record xs (expand P s b n xs)
      if next = xs then none else search t k (n+1) next

theorem search_spec (t : Finset V) (fuel n : ℕ) (xs : Table V) (h : Correct P s b n xs) :
    match search P s b t fuel n xs with
    | none => t ∉ reach P s b (n+fuel)
    | some u => Feasible P s b t u ∧ u.length ≤ n+fuel ∧
        ∀ v, Feasible P s b t v → u.length ≤ v.length := by
  induction fuel generalizing n xs with
  | zero =>
    have e := lookup_spec xs t
    rw [search]
    cases k : lookup t xs <;> rw [k] at e
    · exact fun m => e ((h.2 t).mpr m)
    exact h.1 _ _ e
  | succ k ih =>
    have e := lookup_spec xs t
    rw [search]
    cases l : lookup t xs <;> rw [l] at e
    · have next := advance_correct P s b h
      by_cases fixed : record xs (expand P s b n xs) = xs
      · rw [fixed] at next
        have eq : reach P s b (n+1) = reach P s b n := by
          ext z; rw [← next.2,← h.2]
        simp only [fixed,↓reduceIte,saturated _ _ _ _ eq]
        exact fun m => e ((h.2 t).mpr m)
      simp only [fixed,↓reduceIte]
      rw [show n+(k+1) = n+1+k by omega]
      exact ih _ _ next
    obtain ⟨f,bound,m⟩ := h.1 _ _ e
    exact ⟨f,by omega,m⟩

def shortest (t : Finset V) := search P s b t (2^s.card) 0 [(∅,[])]

theorem shortest_spec (t : Finset V) :
    match shortest P s b t with
    | none => ¬ ∃ u, Feasible P s b t u
    | some u => Feasible P s b t u ∧ ∀ v, Feasible P s b t v → u.length ≤ v.length := by
  have e := search_spec P s b t (2^s.card) 0 _ (correct P s b 0)
  rw [Nat.zero_add,complete] at e
  change (match shortest P s b t with
    | none => ¬ ∃ u, Feasible P s b t u
    | some u => Feasible P s b t u ∧ u.length ≤ 2^s.card ∧
        ∀ v, Feasible P s b t v → u.length ≤ v.length) at e
  cases k : shortest P s b t <;> rw [k] at e
  · exact e
  exact ⟨e.1,e.2.2⟩

end Incidence.RootedPorts.Replay
