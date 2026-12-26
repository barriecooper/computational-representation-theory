module

public import CRT.Representations.Feedback.TreeSolve
public import CRT.Representations.Morphisms.JoinTree

/-!
# Local products for binary constraints

A layout supplies an actual traversal and a charging owner for each
variable. Only entries on the bag are read. Product rows use a default
outside it, so even an empty bag has exactly one empty tuple.
-/

@[expose] public section
namespace Incidence.Bags
open Join

/-- A finite-domain instance. The active relation is directed and may
include diagonal tests. Equal or repeated alternatives are allowed. -/
structure Problem (I A : Type) where
  /-- Ordered domain of each variable. -/
  domain : I → List A
  /-- Interactions to enforce. -/
  active : I → I → Bool
  /-- Local test on the two endpoint choices. -/
  check : I → I → A → A → Bool
  /-- Unary tariff of a variable choice. -/
  fee : I → A → ℕ

/-- Input data for a supplied decomposition. -/
structure Layout (I B : Type) where
  /-- Traversal with one occurrence per bag label. -/
  shape : Shape B
  /-- Enumerated variables in each bag. -/
  bag : B → List I
  /-- A containing bag responsible for payment and reconstruction. -/
  owner : I → B

variable {I A B : Type} (p : Problem I A) (l : Layout I B)

/-- Global feasibility in the original domains. -/
def Feasible (x : I → A) :=
  (∀ i, x i ∈ p.domain i) ∧ ∀ i j, p.active i j = true → p.check i j (x i) (x j) = true

/-- Original bill, counting every variable once. -/
def bill [Fintype I] (x : I → A) := ∑ i, p.fee i (x i)

variable [DecidableEq B]

/-- A width certificate for the links actually scanned by TreeSolve. -/
structure Valid (w : ℕ) : Prop where
  /-- Bag labels occur only once. -/
  unique : distinct l.shape
  /-- No omitted labels. -/
  all : ∀ b, b ∈ nodes l.shape
  /-- Every variable occurs, including isolated ones. -/
  owns : ∀ i, i ∈ l.bag (l.owner i)
  /-- No repeated variable positions in one product. -/
  simple : ∀ b, (l.bag b).Nodup
  /-- Each obligation can be tested locally. -/
  covers : ∀ i j, p.active i j = true → ∃ b, i ∈ l.bag b ∧ j ∈ l.bag b
  /-- Connected occurrences along actual links. -/
  running : Tables.Tree (fun b => {i | i ∈ l.bag b}) (edge l.shape) Set.univ
  /-- Maximum number of positions. -/
  width : ∀ b, (l.bag b).length ≤ w+1

variable [DecidableEq I] [Inhabited A]

/-- Enumerate only the listed variables. Tail products are shared
across all choices for the next position. -/
def tuples : List I → List (I → A)
  | [] => [fun _ => default]
  | i :: is =>
    let tail := tuples is
    (p.domain i).flatMap fun a => tail.map fun x => Function.update x i a

/-- Project an assignment to a canonical bag row. -/
def restrictRow (is : List I) (x : I → A) : I → A :=
  fun i => if i ∈ is then x i else default

/-- Every generated position belongs to its original domain. -/
theorem entries (is : List I) (x : I → A) (h : x ∈ tuples p is) :
    ∀ i ∈ is, x i ∈ p.domain i := by
  induction is generalizing x with
  | nil => simp
  | cons j js ih =>
    rw [tuples] at h
    obtain ⟨a,m,k⟩ := List.mem_flatMap.mp h
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp k
    intro i e
    by_cases u : i = j
    · subst i; simpa using m
    rw [Function.update_of_ne u]
    exact ih y n i ((List.mem_cons.mp e).resolve_left u)

/-- Restriction of any domain assignment occurs in the product. -/
theorem generated (x : I → A) (h : ∀ i, x i ∈ p.domain i) (is : List I) :
    restrictRow is x ∈ tuples p is := by
  induction is with
  | nil => rw [tuples,List.mem_singleton]; funext i; simp [restrictRow]
  | cons j js ih =>
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨x j,h j,List.mem_map.mpr ⟨_,ih,?_⟩⟩
    funext i
    by_cases e : i = j <;> simp [restrictRow,e]

/-- Number of complete tuples before filtering. -/
theorem tuple_bound (d : ℕ) (h : ∀ i, (p.domain i).length ≤ d) (is : List I) :
    (tuples p is).length ≤ d^is.length := by
  induction is with
  | nil => simp [tuples]
  | cons i is ih =>
    have eq (xs : List A) :
        (xs.flatMap fun a => (tuples p is).map fun x => Function.update x i a).length =
        xs.length * (tuples p is).length := by
      induction xs with
      | nil => simp
      | cons a xs k => simp [k,Nat.succ_mul,Nat.add_comm]
    rw [tuples,List.length_cons,pow_succ',eq]
    exact Nat.mul_le_mul (h i) ih

omit [Inhabited A] [DecidableEq I] in
/-- Evaluate every active ordered pair inside this bag. -/
def passes (is : List I) (x : I → A) : Bool :=
  is.all fun i => is.all fun j => !p.active i j || p.check i j (x i) (x j)

omit [Inhabited A] [DecidableEq I] in
/-- Logical meaning of the local filter. -/
theorem passes_iff (is : List I) (x : I → A) :
    passes p is x = true ↔ ∀ i ∈ is, ∀ j ∈ is, p.active i j = true →
      p.check i j (x i) (x j) = true := by
  simp [passes]; grind

variable [DecidableEq A]

/-- Tree input with full separator comparisons and a unique payer. -/
def input : Input B (I → A) where
  rows b := (tuples p (l.bag b)).filter (passes p (l.bag b))
  test b c x y := (l.bag b).all fun i => decide (i ∈ l.bag c → x i = y i)
  price b x := ∑ i ∈ (l.bag b).toFinset, if l.owner i = b then p.fee i (x i) else 0

end Incidence.Bags
