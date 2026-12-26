module

public import CRT.Representations.Feedback.BagWork

/-!
# A width-two fan for every ring of at least three roots

The size parameter is the number of links between fan bags. Bag j
contains the hub and the two consecutive vertices after j. The actual
traversal is a right-associated path, so each link advances by one.
-/

@[expose] public section
namespace Incidence.RingFan
open Join Bags
/-- Vertices of the interaction ring. -/
abbrev V (n : ℕ) := Fin (n+3)
/-- One label per triangular fan bag. -/
abbrev B (n : ℕ) := Fin (n+1)
variable {n : ℕ}

/-- Cyclic successor, wrapping the last vertex to zero. -/
def nextV (i : V n) : V n :=
  if h : i.val+1 < n+3 then ⟨i.val+1,h⟩ else 0

/-- Both orientations of each neighbouring pair. -/
def adjacent (i j : V n) := decide (nextV i = j ∨ nextV j = i)

/-- Three different positions, including the hub. -/
def triangle (b : B n) : List (V n) :=
  [0,⟨b.val+1,by omega⟩,⟨b.val+2,by omega⟩]

/-- Suffix path with k links and first label n-k. -/
def path (n : ℕ) : ℕ → Shape (B n)
  | 0 => .tip ⟨n,by omega⟩
  | k+1 => .join (.tip ⟨n-(k+1),by omega⟩) (path n k)

/-- First bag containing this non-hub vertex, with the hub assigned to zero. -/
def pay (i : V n) : B n := ⟨i.val-2,by omega⟩

/-- Complete fan with n links. -/
def fan (n : ℕ) : Layout (V n) (B n) := ⟨path n n,triangle,pay⟩

private theorem top (n k : ℕ) : (root (path n k)).val = n-k := by
  cases k <;> simp [path,root]

private theorem segment (k : ℕ) (b : B n) :
    b ∈ nodes (path n k) ↔ n-k ≤ b.val := by
  induction k with
  | zero => simp [path,nodes,Fin.ext_iff]; omega
  | succ k ih =>
    rw [path,nodes,Finset.mem_union,ih]
    simp [nodes,Fin.ext_iff]
    omega

private theorem unique (k : ℕ) (h : k ≤ n) : distinct (path n k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [path,distinct]
    refine ⟨trivial,ih (by omega),?_⟩
    rw [nodes,Finset.disjoint_singleton_left,segment]
    change ¬ n-k ≤ n-(k+1)
    omega

private theorem link (k : ℕ) (a b : B n) (ha : n-k ≤ a.val)
    (hb : b.val = a.val+1) : edge (path n k) a b := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [path,edge]
    by_cases h : n-k ≤ a.val
    · exact .inr (.inl (ih h))
    right; right
    constructor
    · apply Fin.ext; simp [root]; omega
    apply Fin.ext; rw [top]; omega

private theorem running (k : ℕ) (h : k ≤ n) :
    Tables.Tree (fun b : B n => {i | i ∈ triangle b}) (edge (path n n))
      {b | b.val ≤ k} := by
  induction k with
  | zero =>
    rw [show {b : B n | b.val ≤ 0} = {(0 : B n)} by ext b; simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,Fin.ext_iff,Fin.val_zero]; omega]
    exact .root _
  | succ k ih =>
    let a : B n := ⟨k,by omega⟩
    let b : B n := ⟨k+1,by omega⟩
    have eq : {j : B n | j.val ≤ k+1} = insert b {j | j.val ≤ k} := by
      ext j; simp [b,Fin.ext_iff]; omega
    rw [eq]
    refine .attach (ih (by omega)) (i := a) (by simp [a])
      (by simp [b]) (link _ _ _ (by omega) rfl) ?_
    intro j m i u z
    simp only [Set.mem_ofPred_eq,triangle,List.mem_cons,List.not_mem_nil,or_false,
      Fin.ext_iff,Fin.val_zero,a,b] at *
    omega

private theorem cover (i : V n) : ∃ b : B n, i ∈ triangle b ∧ nextV i ∈ triangle b := by
  refine ⟨⟨min (i.val-1) n,by omega⟩,?_⟩
  unfold nextV
  split <;> simp only [triangle,List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,Fin.val_zero,true_or,and_true] <;> omega

/-- Every problem on this ring has a certified layout independently of
its actual candidate lists and tariffs. -/
theorem valid {A : Type} (p : Problem (V n) A) (e : p.active = adjacent) :
    Valid p (fan n) 2 := by
  refine ⟨unique n le_rfl,fun b => (segment _ b).mpr (by omega),?_,?_,?_,?_,fun _ => by simp [fan,triangle]⟩
  · intro i; simp only [fan,pay,triangle,List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,Fin.val_zero]; omega
  · intro b; simp [fan,triangle]
  · intro i j h
    rw [e,adjacent,decide_eq_true_eq] at h
    rcases h with rfl|rfl
    · exact cover _
    obtain ⟨b,x,y⟩ := cover j
    exact ⟨b,y,x⟩
  have a := running (n := n) n le_rfl
  rw [show {b : B n | b.val ≤ n} = Set.univ by ext b; simp; omega] at a
  exact a

/-- One link per additional triangular bag. -/
theorem length (n k : ℕ) : links (path n k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [path,links,ih]

/-- At most eight generated tuples per bag and 64 tests per link
before taking any pruning into account. -/
theorem fan_work {A : Type} [Inhabited A] [DecidableEq A] (p : Problem (V n) A)
    (e : p.active = adjacent) (h : ∀ i, (p.domain i).length ≤ 2) :
    generatedCount p (fan n) (path n n) ≤ (n+1)*8 ∧
    (run (input p (fan n)) (path n n)).2 ≤ n*64 := by
  have x := all_products (valid p e) h (path n n)
  have y := scans (valid p e) h (path n n)
  rw [length] at x y
  exact ⟨x,y.1.trans y.2⟩

end Incidence.RingFan
