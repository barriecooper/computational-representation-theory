module

public import CRT.Representations.Feedback.RootTree

/-!
# Conditional minima on rooted trees

Join attaches the root of the right subtree to the root of the left.
A trace is a persistent function, read only on its subtree.
-/

@[expose] public section
namespace Incidence.Join
variable {I A : Type} [DecidableEq I]

/-- Ordered traversal, with one leaf per occurrence. -/
inductive Shape (I : Type) where
  | tip (i : I)
  | join (left right : Shape I)
open Shape

def root : Shape I → I
  | tip i => i
  | join l _ => root l

def nodes : Shape I → Finset I
  | tip i => {i}
  | join l r => nodes l ∪ nodes r

def edge : Shape I → I → I → Prop
  | tip _,_,_ => False
  | join l r,i,j => edge l i j ∨ edge r i j ∨ i = root l ∧ j = root r

def distinct : Shape I → Prop
  | tip _ => True
  | join l r => distinct l ∧ distinct r ∧ Disjoint (nodes l) (nodes r)

structure Input (I A : Type) where
  rows : I → List A
  test : I → I → A → A → Bool
  price : I → A → ℕ

structure Plan (I A : Type) where
  pick : I → A
  bill : ℕ

abbrev P (I A : Type) := Plan I A

/-- Linear scan retaining the first minimum. -/
def best : List (P I A) → Option (P I A)
  | [] => none
  | x::xs => match best xs with
    | none => some x
    | some y => if x.bill ≤ y.bill then some x else some y

omit [DecidableEq I] in
theorem scan (xs : List (P I A)) :
    match best xs with
    | none => xs = []
    | some y => y ∈ xs ∧ ∀ x ∈ xs, y.bill ≤ x.bill := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [best]
    cases e : best xs with
    | none => rw [e] at ih; change xs = [] at ih; simp [ih]
    | some y =>
      rw [e] at ih
      change y ∈ xs ∧ ∀ z ∈ xs, y.bill ≤ z.bill at ih
      by_cases h : x.bill ≤ y.bill
      · simp [h]; exact fun z m => h.trans (ih.2 z m)
      · simp [h,ih.1,le_of_not_ge h]; exact ih.2

variable (d : Input I A)

def legal (s : Shape I) (x : I → A) :=
  (∀ i ∈ nodes s, x i ∈ d.rows i) ∧
  ∀ i j, edge s i j → d.test i j (x i) (x j) = true

def cost (s : Shape I) (x : I → A) := ∑ i ∈ nodes s, d.price i (x i)

def merge (r : Shape I) (x y : P I A) : P I A :=
  ⟨fun i => if i ∈ nodes r then y.pick i else x.pick i, x.bill+y.bill⟩

def choices (l r : Shape I) (ys : List (P I A)) (x : P I A) :=
  ys.filter fun y => d.test (root l) (root r) (x.pick (root l)) (y.pick (root r))

/-- Count one test for every right entry scanned for each left entry. -/
def run : Shape I → List (P I A) × ℕ
  | tip i => ((d.rows i).map fun a => ⟨fun _ => a,d.price i a⟩,0)
  | join l r =>
    let (xs,m) := run l
    let (ys,n) := run r
    (xs.filterMap (fun x => (best (choices d l r ys x)).map (merge r x)),
      m+n+xs.length*ys.length)

def solve (s : Shape I) := best (run d s).1

def budget : Shape I → ℕ
  | tip _ => 0
  | join l r => budget l + budget r + (d.rows (root l)).length*(d.rows (root r)).length

theorem work (s : Shape I) :
    (run d s).1.length ≤ (d.rows (root s)).length ∧ (run d s).2 ≤ budget d s := by
  induction s with
  | tip i => simp [run,root,budget]
  | join l r a b =>
    simp only [run,root,budget]
    exact ⟨(List.length_filterMap_le _ _).trans a.1,
      Nat.add_le_add (Nat.add_le_add a.2 b.2) (Nat.mul_le_mul a.1 b.1)⟩

theorem inside (s : Shape I) : root s ∈ nodes s := by
  induction s <;> simp_all [nodes,root]

theorem ends (s : Shape I) (i j : I) (h : edge s i j) : i ∈ nodes s ∧ j ∈ nodes s := by
  induction s with
  | tip => simp [edge] at h
  | join l r a b =>
    simp only [edge] at h
    simp only [nodes,Finset.mem_union]
    rcases h with h|h|⟨rfl,rfl⟩
    · exact ⟨.inl (a h).1,.inl (a h).2⟩
    · exact ⟨.inr (b h).1,.inr (b h).2⟩
    · exact ⟨.inl (inside l),.inr (inside r)⟩

omit [DecidableEq I] in
theorem winner {xs : List (P I A)} {x} (h : best xs = some x) :
    x ∈ xs ∧ ∀ z ∈ xs, x.bill ≤ z.bill := by
  have a := scan xs
  rw [h] at a
  exact a

omit [DecidableEq I] in
theorem found {xs : List (P I A)} {x} (h : x ∈ xs) :
    ∃ y, best xs = some y ∧ y.bill ≤ x.bill := by
  cases e : best xs with
  | some y => exact ⟨y,rfl,(winner e).2 _ h⟩
  | none =>
    have a := scan xs
    rw [e] at a
    change xs = [] at a
    simp [a] at h

theorem sound (s : Shape I) (hs : distinct s) (x : P I A) (hx : x ∈ (run d s).1) :
    legal d s x.pick ∧ x.bill = cost d s x.pick := by
  induction s generalizing x with
  | tip i =>
    simp only [run,List.mem_map] at hx
    obtain ⟨a,m,rfl⟩ := hx
    simp [legal,nodes,edge,cost,m]
  | join l r a b =>
    obtain ⟨hl,hr,dis⟩ := hs
    simp only [run,List.mem_filterMap,Option.map_eq_some_iff] at hx
    obtain ⟨u,mu,v,e,rfl⟩ := hx
    obtain ⟨mv,t⟩ := List.mem_filter.mp (winner e).1
    obtain ⟨⟨al,el⟩,cl⟩ := a hl u mu
    obtain ⟨⟨ar,er⟩,cr⟩ := b hr v mv
    have L (i) (m : i ∈ nodes l) : (merge r u v).pick i = u.pick i :=
      by simp [merge,Finset.disjoint_left.mp dis m]
    have R (i) (m : i ∈ nodes r) : (merge r u v).pick i = v.pick i := by simp [merge,m]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i m
      rw [nodes,Finset.mem_union] at m
      rcases m with m|m
      · rw [L i m]; exact al _ m
      · rw [R i m]; exact ar _ m
    · intro i j m
      rw [edge] at m
      rcases m with m|m|⟨rfl,rfl⟩
      · rw [L i (ends l i j m).1,L j (ends l i j m).2]; exact el _ _ m
      · rw [R i (ends r i j m).1,R j (ends r i j m).2]; exact er _ _ m
      · rw [L _ (inside l),R _ (inside r)]; exact t
    · rw [cost,nodes,Finset.sum_union dis]
      change u.bill+v.bill = _
      rw [cl,cr]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i m => by rw [L i m])
        (Finset.sum_congr rfl fun i m => by rw [R i m])

/-- Every extendible root value survives at no greater cost. -/
theorem complete (s : Shape I) (hs : distinct s) (x : I → A) (h : legal d s x) :
    ∃ p ∈ (run d s).1, p.pick (root s) = x (root s) ∧ p.bill ≤ cost d s x := by
  induction s with
  | tip i =>
    refine ⟨⟨fun _ => x i,d.price i (x i)⟩,?_,rfl,by simp [cost,nodes]⟩
    exact List.mem_map.mpr ⟨_,h.1 i (by simp [nodes]),rfl⟩
  | join l r a b =>
    obtain ⟨hl,hr,dis⟩ := hs
    simp only [legal,nodes,Finset.mem_union,edge] at h
    obtain ⟨u,mu,eu,cu⟩ := a hl ⟨fun i m => h.1 i (.inl m),fun i j m => h.2 i j (.inl m)⟩
    obtain ⟨v,mv,ev,cv⟩ := b hr ⟨fun i m => h.1 i (.inr m),fun i j m => h.2 i j (.inr (.inl m))⟩
    have m : v ∈ choices d l r (run d r).1 u := by
      apply List.mem_filter.mpr
      exact ⟨mv,by rw [eu,ev]; exact h.2 _ _ (.inr (.inr ⟨rfl,rfl⟩))⟩
    obtain ⟨w,e,c⟩ := found m
    refine ⟨merge r u w,?_,?_,?_⟩
    · simp only [run,List.mem_filterMap]
      exact ⟨u,mu,by rw [e]; rfl⟩
    · simpa [merge,root,Finset.disjoint_left.mp dis (inside l)] using eu
    · rw [cost,nodes,Finset.sum_union dis]
      exact Nat.add_le_add cu (c.trans cv)

theorem optimum (s : Shape I) (hs : distinct s) {p} (e : solve d s = some p) :
    legal d s p.pick ∧ p.bill = cost d s p.pick ∧
      ∀ x, legal d s x → p.bill ≤ cost d s x := by
  obtain ⟨a,b⟩ := sound d s hs _ (winner e).1
  refine ⟨a,b,fun x h => ?_⟩
  obtain ⟨u,m,_,c⟩ := complete d s hs x h
  exact ((winner e).2 _ m).trans c

theorem failure (s : Shape I) (hs : distinct s) :
    solve d s = none ↔ ¬ ∃ x, legal d s x := by
  constructor
  · rintro e ⟨x,h⟩
    obtain ⟨u,m,_⟩ := complete d s hs x h
    obtain ⟨_,a,_⟩ := found m
    cases e.symm.trans a
  · intro h
    cases e : solve d s with
    | none => rfl
    | some p => exact (h ⟨_,(optimum d s hs e).1⟩).elim

end Incidence.Join
