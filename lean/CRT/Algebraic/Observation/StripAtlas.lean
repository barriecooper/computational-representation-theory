module

public import CRT.Algebraic.Observation.ServiceWalk

/-!
# Dyadic strip with horizontal neighbours

A level j cell has horizontal index below 2^j. Parent and child moves
join neighbouring bands, horizontal moves stop at the sides. Use
`layers` and `descend` to cover a cutoff from a shallower installation.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Strip

/-- A cell of the first N+1 bands. No boundary point at infinite level. -/
structure Cell (N : ℕ) where
  level : ℕ
  col : ℕ
  cutoff : level ≤ N
  inside : col < 2^level

variable {N : ℕ}

/-- A parent shares half its horizontal interval with each child. -/
def Child (x y : Cell N) := y.level = x.level+1 ∧ y.col / 2 = x.col

/-- Include both vertical directions and horizontal motion without wrapping. -/
def Edge (x y : Cell N) := Child x y ∨ Child y x ∨
  (x.level = y.level ∧ x.col ≤ y.col+1 ∧ y.col ≤ x.col+1)

/-- Traversal is undirected on this mesh. -/
theorem sym (x y : Cell N) (h : Edge x y) : Edge y x := by
  unfold Edge at *
  grind

/-- A nonroot cell has its unique dyadic parent inside the cutoff. -/
theorem up (x : Cell N) (h : 0 < x.level) : ∃ y, Child y x := by
  have e : x.level = x.level-1+1 := by omega
  have bound := x.inside
  rw [e,pow_succ] at bound
  exact ⟨⟨x.level-1,x.col/2,by have := x.cutoff; omega,(Nat.div_lt_iff_lt_mul (by decide)).mpr bound⟩,e,rfl⟩

/-- Every cell can be reached from the prefix in the excess depth. -/
theorem descend (D R : ℕ) (x : Cell N) (h : x.level ≤ D+R) :
    ∃ y, y.level ≤ D ∧ Walk Edge R y x := by
  induction R generalizing x with
  | zero => exact ⟨x,h,.stay ..⟩
  | succ R ih =>
    by_cases a : x.level ≤ D
    · exact ⟨x,a,.stay ..⟩
    obtain ⟨z,hz⟩ := up x (by omega)
    obtain ⟨y,hy,w⟩ := ih z (by have := hz.1; omega)
    exact ⟨y,hy,w.join (.step (.inl hz) (.stay 0 _))⟩

/-- Unique coarsest cell, also present at cutoff zero. -/
def root (N : ℕ) : Cell N := ⟨0,0,Nat.zero_le _,by decide⟩

/-- The root reaches every band by the cutoff depth. -/
theorem rootWalk (x : Cell N) : Walk Edge N (root N) x := by
  obtain ⟨y,hy,w⟩ := descend 0 N x (by simpa using x.cutoff)
  have e : y = root N := by
    cases y with
    | mk j i _ hi =>
      change j ≤ 0 at hy
      have : j = 0 := by omega
      subst j
      have : i = 0 := by simpa using hi
      subst i
      rfl
  exact e ▸ w

/-- Actual shortest path metric in the truncated strip, including shortcuts. -/
def graph (N : ℕ) : Graph (Cell N) where
  edge := Edge
  sym := sym
  paths x y := ⟨N+N,((rootWalk x).flip sym).join (rootWalk y)⟩

/-- Total constructor for the finite enumeration. Invalid coordinates use the root. -/
def atCell (N j i : ℕ) : Cell N :=
  if h : j ≤ N ∧ i < 2^j then ⟨j,i,h.1,h.2⟩ else root N

/-- Install each band through D, including both endpoints of the level range. -/
noncomputable def layers (N D : ℕ) : Finset (Cell N) :=
  (range (D+1)).biUnion fun j => (range (2^j)).image (atCell N j)

/-- Membership for every requested band, without requiring a full grid installation. -/
theorem member (x : Cell N) {D : ℕ} (h : x.level ≤ D) : x ∈ layers N D := by
  refine mem_biUnion.mpr ⟨x.level,mem_range.mpr (by omega),mem_image.mpr
    ⟨x.col,mem_range.mpr x.inside,?_⟩⟩
  simp [atCell,x.cutoff,x.inside]

/-- The prefix has fewer than twice as many starts as its deepest band. -/
theorem prefixSize (N D : ℕ) : (layers N D).card + 1 ≤ 2 * 2^D := by
  have h : (layers N D).card ≤ ∑ j ∈ range (D+1), 2^j :=
    card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le.trans (card_range _).le)
  apply (Nat.add_le_add_right h 1).trans
  clear h
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ,pow_succ]
    omega

/-- Master layers construction for all integer movement-plus-error budgets. -/
theorem upper (N r e : ℕ) :
    Feasible (graph N).gauge (travel Edge) Set.univ (2*2^(N-(r+e))-1) r 1 e := by
  apply ((graph N).budget _ r e (by decide : 0 < 1)).mpr
  refine ⟨layers N (N-(r+e)),by have := prefixSize N (N-(r+e)); omega,?_⟩
  intro x
  obtain ⟨y,hy,w⟩ := descend (N-(r+e)) (r+e) x (by have := x.cutoff; omega)
  exact ⟨y,member _ hy,w⟩

end Strip

end Incidence.Access
