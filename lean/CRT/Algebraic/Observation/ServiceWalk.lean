module

public import CRT.Algebraic.Observation.AccessCover

/-!
# When movement and approximation add

`Walk` follows a directed relation and allows early termination.
`Graph.patch` splits a path when field distance and legal moves come
from the same connected undirected graph. `Graph.budget` links a ball
cover to the actual branching readers. No rectangularity is required.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

variable {X Y : Type} {E : X → X → Prop} {x y z : X} {i j : ℕ}

/-- A path with at most the indicated number of unit moves. -/
inductive Walk (E : X → X → Prop) : ℕ → X → X → Prop
  | stay (r x) : Walk E r x x
  | step {r x y z} : E x y → Walk E r y z → Walk E (r+1) x z

/-- Waiting does not require a loop in the dependency relation. -/
theorem Walk.more (h : Walk E i x y) (b : i ≤ j) : Walk E j x y := by
  induction h generalizing j with
  | stay => exact .stay ..
  | step edge _ ih =>
    cases j with
    | zero => omega
    | succ => exact .step edge (ih (by omega))

/-- Concatenation pays for both segments. -/
theorem Walk.join (h : Walk E i x y) (g : Walk E j y z) : Walk E (i+j) x z := by
  induction h with
  | stay => exact g.more (by omega)
  | step edge _ ih => rw [Nat.succ_add]; exact .step edge (ih g)

/-- Split after at most i moves. If the walk ended earlier, stay there. -/
theorem Walk.split (h : Walk E (i+j) x z) :
    ∃ y, Walk E i x y ∧ Walk E j y z := by
  induction i generalizing x with
  | zero => exact ⟨x,.stay ..,by simpa using h⟩
  | succ i ih =>
    rw [Nat.succ_add] at h
    cases h with
    | stay => exact ⟨_,.stay ..,.stay ..⟩
    | step e p =>
      obtain ⟨y,a,b⟩ := ih p
      exact ⟨y,.step e a,b⟩

/-- Reversal needs permission on each edge. -/
theorem Walk.flip (h : Walk E i x y) (sym : ∀ a b, E a b → E b a) : Walk E i y x := by
  induction h with
  | stay => exact .stay ..
  | step e _ ih => exact ih.join (.step (sym _ _ e) (.stay 0 _))

/-- Substituting a short path per paid edge gives a multiplicative stretch. -/
theorem Walk.map {F : Y → Y → Prop} (f : X → Y) (c : ℕ)
    (edge : ∀ a b, E a b → Walk F c (f a) (f b))
    (h : Walk E i x y) : Walk F (c*i) (f x) (f y) := by
  induction h with
  | stay => exact .stay ..
  | step e _ ih => rw [Nat.mul_succ,Nat.add_comm]; exact (edge _ _ e).join ih

/-- Each site is readable after a directed walk. -/
def travel (E : X → X → Prop) : Network X :=
  ⟨Walk E,fun h w => w.more h⟩

/-- Data needed to identify graph variation with a finite distance. -/
structure Graph (X : Type) where
  edge : X → X → Prop
  sym : ∀ a b, edge a b → edge b a
  paths : ∀ a b, ∃ n, Walk edge n a b

/-- Ball cover with the centre as the departure point. -/
def Cover (E : X → X → Prop) (S : Finset X) (R : ℕ) :=
  ∀ x, ∃ s ∈ S, Walk E R s x

namespace Graph

variable (G : Graph X)

/-- Shortest length, with attainment witnessed by a walk. -/
noncomputable def length (x y : X) := Nat.find (G.paths x y)

/-- An allowed walk and the corresponding distance comparison are equivalent. -/
theorem near (x y : X) (n : ℕ) : G.length x y ≤ n ↔ Walk G.edge n x y :=
  ⟨fun h => (Nat.find_spec (G.paths x y)).more h, Nat.find_min' (G.paths x y)⟩

private theorem shortest (x y : X) : Walk G.edge (G.length x y) x y :=
  (G.near x y _).mp le_rfl

/-- The distance of the very same graph, valued in the reals. -/
noncomputable def gauge : Gauge X where
  d x y := G.length x y
  self x := by exact_mod_cast Nat.eq_zero_of_le_zero ((G.near x x 0).mpr (.stay ..))
  symm x y := by
    exact_mod_cast le_antisymm ((G.near x y _).mpr ((G.shortest y x).flip G.sym))
      ((G.near y x _).mpr ((G.shortest x y).flip G.sym))
  tri x y z := by
    exact_mod_cast (G.near x z _).mpr ((G.shortest x y).join (G.shortest y z))

/-- The common integer radius test uses a real path prefix, then allows the
field to vary over the remaining suffix. -/
theorem patch (s x : X) (r e : ℕ) :
    Patch G.gauge (travel G.edge) r e s x ↔ Walk G.edge (r+e) s x := by
  constructor
  · rintro ⟨y,h,a⟩
    have b : G.length x y ≤ e := by
      change (G.length x y : ℝ) ≤ e at a
      exact_mod_cast a
    exact Walk.join h (((G.near _ _ _).mp b).flip G.sym)
  · intro h
    obtain ⟨y,a,b⟩ := h.split
    refine ⟨y,a,?_⟩
    change (G.length x y : ℝ) ≤ e
    exact_mod_cast (G.near _ _ _).mpr (b.flip G.sym)

/-- Optimisation over all preinstalled sets and adaptive policies. -/
theorem budget (m r e : ℕ) {b : ℕ} (pos : 0 < b) :
    Feasible G.gauge (travel G.edge) Set.univ m r b e ↔
      ∃ S : Finset X, S.card ≤ m ∧ Cover G.edge S (r+e) := by
  rw [install _ _ _ _ _ pos]
  simp [Cover,G.patch]

/-- A map with short edge simulations and coarsely dense image carries
every feasible service to the indicated new caps. -/
theorem compare (H : Graph Y) (f : X → Y) (p : Y → X) (c a : ℕ)
    (edge : ∀ u v, G.edge u v → Walk H.edge c (f u) (f v))
    (round : ∀ y, Walk H.edge a y (f (p y))) {m r b e : ℕ} (pos : 0 < b)
    (h : Feasible G.gauge (travel G.edge) Set.univ m r b e) :
    Feasible H.gauge (travel H.edge) Set.univ m (c*r) 1 (↑(a+c*e) : ℝ) := by
  refine transfer _ _ _ _ pos h f f p (fun _ _ => trivial)
    (fun _ _ w => Walk.map f c edge w) ?_
  intro y _ x d
  change (G.length (p y) x : ℝ) ≤ e at d
  have w := (G.near _ _ e).mp (by exact_mod_cast d)
  change (H.length y (f x) : ℝ) ≤ _
  exact_mod_cast (H.near _ _ _).mpr ((round y).join (w.map f c edge))

end Graph

end Incidence.Access
