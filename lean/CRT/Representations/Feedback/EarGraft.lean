module

public import CRT.Representations.Feedback.EarExchange
public import CRT.Representations.Feedback.SectionSolve

/-!
# Rebuilding the executable traversal

Graft a fresh tip at the unique occurrence of its parent. The combined
certificate identifies the exact directed schedule as well as the
running-intersection construction on those very edges.
-/

@[expose] public section
namespace Incidence.Ears
open Join ChargedRunner
variable {I T : Type} [DecidableEq I] {R : I → Set T} {J : Set I} {i j : I}

/-- Replace the parent tip in place, preserving all old boundary labels. -/
def graft (i j : I) : Shape I → Shape I
  | .tip x => if x = i then .join (.tip x) (.tip j) else .tip x
  | .join l r => .join (graft i j l) (graft i j r)

/-- Grafting below any tip preserves the exposed root. -/
theorem graftRoot (s : Shape I) : root (graft i j s) = root s := by
  induction s with
  | tip => simp [graft]; split <;> rfl
  | join l r a _ => exact a

private theorem labels (s : Shape I) (x : I) :
    x ∈ nodes (graft i j s) ↔ x ∈ nodes s ∨ i ∈ nodes s ∧ x = j := by
  induction s with
  | tip => simp [graft]; split <;> simp [nodes] <;> grind
  | join l r a b => simp only [graft,nodes,Finset.mem_union,a,b]; grind

/-- Directed links after one graft, including the absent parent case. -/
theorem connections (s : Shape I) (x y : I) :
    edge (graft i j s) x y ↔ edge s x y ∨ i ∈ nodes s ∧ x = i ∧ y = j := by
  induction s with
  | tip => simp [graft]; split <;> simp [nodes,edge,root] <;> grind
  | join l r a b => simp only [graft,nodes,edge,graftRoot,Finset.mem_union,a,b]; grind

private theorem once (s : Shape I) (h : distinct s) (n : j ∉ nodes s) :
    distinct (graft i j s) := by
  induction s with
  | tip => simp [graft]; split <;> simp_all [distinct,nodes]; grind
  | join l r a b =>
    simp only [nodes,Finset.mem_union,not_or] at n
    refine ⟨a h.1 n.1,b h.2.1 n.2,Finset.disjoint_left.mpr ?_⟩
    intro x u v
    have k := Finset.disjoint_left.mp h.2.2
    rw [labels] at u v
    grind

omit [DecidableEq I] in
/-- More available links preserve a running-intersection construction. -/
theorem widenTree {e f : I → I → Prop} (h : Tables.Tree R e J)
    (a : ∀ x y, e x y → f x y) : Tables.Tree R f J := by
  induction h with
  | root => exact .root _
  | attach _ m n l b ih => exact .attach ih m n (a _ _ l) b

/-- The returned traversal has precisely the declared labels and tests. -/
structure Certified (R : I → Set T) (J : Set I) (s : Shape I) : Prop where
  /-- No label is billed twice. -/
  unique : distinct s
  /-- Coverage in both directions. -/
  covers : ∀ x, x ∈ nodes s ↔ x ∈ J
  /-- No extra edges beyond the directed construction. -/
  exactLinks : Schedule I J (edge s)
  /-- All shared states propagate along tested links. -/
  running : Tables.Tree R (edge s) J

/-- A one-label traversal needs no tests. -/
theorem single (R : I → Set T) (i : I) : Certified R {i} (.tip i) :=
  ⟨trivial,by simp [nodes],Schedule.root i,.root _⟩

/-- Restore one deletion, including at an internal branching node. -/
theorem restore {s : Shape I} (c : Certified R J s) (m : i ∈ J) (n : j ∉ J)
    (a : ∀ l ∈ J, ∀ t ∈ R l, t ∈ R j → t ∈ R i) :
    Certified R (insert j J) (graft i j s) := by
  have eq : edge (graft i j s) = fun x y => edge s x y ∨ x = i ∧ y = j := by
    funext x y
    simp [connections,c.covers,m]
  refine ⟨once s c.unique (fun h => n ((c.covers j).mp h)),?_,?_,?_⟩
  · intro x; simp [labels,c.covers,m,or_comm]
  · rw [eq]; exact .attach c.exactLinks m n
  · rw [eq]
    exact .attach (widenTree c.running (fun _ _ h => .inl h)) m n (.inr ⟨rfl,rfl⟩) a

end Incidence.Ears
