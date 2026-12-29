module

public import CRT.Boolean.Quadratic.PencilSlice

/-! # Two extra gates cannot realize an order-three pencil

The first four products give a short restriction or a grid. In the latter
case an essential slice has twice as many dimensions as the remaining gates,
so collective extraction would violate the parallel perimeter.
-/

@[expose] public section
namespace Incidence.BooleanQuadratic.Pairs
open Module Submodule

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {f h : V → F} {J : Dual F V →ₗ[F] Dual F V} {r k : ℕ}

/-- At any cut, the independent grid branch flattens when the input
dimension covers the prefix once and the continuation twice. -/
theorem Pencil.gridLift {a : Quad f} {b : Quad h} (p : Pencil a b J)
    {m s : ℕ} {S T : Space V} {D : Set V} {K : Submodule F V}
    (g : Grid m D K) (w : Window S D m) (tail : Tail S s T)
    (size : m + 2*s ≤ finrank F V) (read : required (pair f h) ≤ T) :
    Computes true (pair f h) (m+s) := by
  obtain ⟨U,x,d,e,full⟩ := g.full p
  have q : Quiet (slice U x) S ⊤ := fun v m y _ z =>
    congrFun (congrFun (w.clear e v m) y) z
  have low : ∀ i, Quad (pair f h i) := by intro u; cases u; exact a; exact b
  exact tail.lift w q (by omega) full low (fun u => sliceQuad (low u) U x) read

/-- For three full prices r ≥ 6, the binary order-three relation rules
out every chronological budget below r+3. The dimension inequality can
also be read directly from one full price. -/
theorem Pencil.lower {a : Quad f} {b : Quad h} (p : Pencil a b J)
    (size : 2*r ≤ finrank F V) (n : 6 ≤ r) (i : r ≤ cost f)
    (j : r ≤ cost h) (l : r ≤ cost (f+h)) (t : Computes false (pair f h) k) :
    r+3 ≤ k := by
  by_contra! small
  let s := r-2
  have eq : s+2 = r := by unfold s; omega
  obtain ⟨T,tr,read⟩ := pad t (show k ≤ 4+s by omega)
  obtain ⟨S,pre,tail⟩ := cut tr
  obtain ⟨D,K,g,w⟩ := (dichotomy pre).resolve_left
    (rejectShort a b (by omega) (by omega) (by omega) (by omega) tail read)
  have flat := p.gridLift g w tail (by omega) read
  have := perimeter a b flat
  omega

/-- The same lower bound for actual gates and shared Boolean expressions. -/
theorem circuitLower {I : Type} [Fintype I] {u v : (I → F) → F}
    {L : Dual F (I → F) →ₗ[F] Dual F (I → F)} {a : Quad u} {b : Quad v}
    (p : Pencil a b L) (size : 2*r ≤ Fintype.card I) (n : 6 ≤ r)
    (i : r ≤ cost u) (j : r ≤ cost v) (l : r ≤ cost (u+v))
    (t : XAG.Realizes false (pair u v) k) : r+3 ≤ k :=
  by classical exact p.lower (by simpa using size) n i j l (XAG.exact_iff.mp t)

end Incidence.BooleanQuadratic.Pairs
