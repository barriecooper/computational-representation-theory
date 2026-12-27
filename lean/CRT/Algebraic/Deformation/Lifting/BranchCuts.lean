module

public import CRT.Algebraic.Deformation.Lifting.BranchAction

/-!
# Incidence, cuts and forests
A forest is presented by a separating cut after deletion of each edge.
This formulation includes isolated vertices and provides certificates for
integration without needing a root order.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Branch
open Matrix Module RegularShear
variable {t m k : ℕ}

variable (G : Diagram t m)

/-- Two labels share a vertex. Includes the reflexive case. -/
def Touch (e f : Fin m) := G.src e = G.src f ∨ G.dst e = G.dst f

/-- A support is contained in a single source or sink star, including empty support. -/
def Star (S : Fin m → Prop) :=
  (∀ e f, S e → S f → G.src e = G.src f) ∨ (∀ e f, S e → S f → G.dst e = G.dst f)

/-- In a bipartite graph pairwise incidence forces one common endpoint. -/
theorem starIff (S : Fin m → Prop) : Star G S ↔ ∀ e f, S e → S f → Touch G e f := by
  constructor
  · rintro (h|h) e f a b
    · exact Or.inl (h e f a b)
    exact Or.inr (h e f a b)
  intro h
  unfold Star
  by_cases c : ∀ e f, S e → S f → G.src e = G.src f
  · exact Or.inl c
  push Not at c
  obtain ⟨e,f,a,b,l⟩ := c
  have w := (h e f a b).resolve_left l
  have u (j) (v : S j) : G.dst j = G.dst f := by
    rcases h j e v a with s|s
    · exact (h j f v b).resolve_left (fun t => l (s.symm.trans t))
    exact s.trans w
  exact Or.inr fun i j v y => (u i v).trans (u j y).symm

/-- An edge deletion separates its endpoints when a cut crosses that edge alone. -/
structure Cut (e : Fin m) where
  /-- The side containing the source. -/
  side : Fin t → Prop
  /-- The source belongs to this side. -/
  yes : side (G.src e)
  /-- The sink belongs to the complement. -/
  no : ¬ side (G.dst e)
  /-- Other edges stay on one side. -/
  same : ∀ f, f ≠ e → (side (G.src f) ↔ side (G.dst f))

/-- Every edge is a bridge. -/
def Forest : Prop := ∀ e, Nonempty (Cut G e)

/-- No two disjoint edges admit a second matching on their endpoints. -/
def NoSquare : Prop := ∀ e f a b, ¬ Touch G e f →
  G.dst a = G.dst e → G.src a = G.src f →
  G.dst b = G.dst f → G.src b = G.src e → False

/-- A square would give a path around the cut. -/
theorem noSquare (forest : Forest G) : NoSquare G := by
  intro e f a b ne da sa db sb
  obtain ⟨c⟩ := forest e
  have ea : a ≠ e := by rintro rfl;exact ne (Or.inl sa)
  have eb : b ≠ e := by rintro rfl;exact ne (Or.inr db)
  have ef : f ≠ e := by rintro rfl;exact ne (Or.inl rfl)
  have v := c.same a ea
  have w := c.same b eb
  rw [da,sa] at v
  rw [db,sb] at w
  exact c.no (v.mp ((c.same f ef).mpr (w.mp c.yes)))

end Incidence.BilinearTensor.Branch
