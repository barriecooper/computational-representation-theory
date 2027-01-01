module

public import CRT.Algebraic.Observation.RingAtlas
public import CRT.Algebraic.Observation.StripGrowth

/-!
# Serving an annulus at a given error

`lower` charges every installation against test queries on one ray.
`route` and `upper` use the quotient rule and stop after at most r moves.
The final block is truncated and the read may occur before the query.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Ring

variable {N C : ℕ}

/-- Match a test depth to its slot in the radial interval of its assigned
start. A single fixed sector suffices to test every competing placement. -/
theorem capacity {S : Finset (Cell N C)} {R : ℕ} (h : Cover Edge S R) :
    N+1 ≤ S.card * (2*R+1) := by
  apply count S (fun s i => Walk Edge R s (i,0)) (fun i => h _)
    (fun s i => i.val + R - s.1.val)
  · intro s i w
    obtain ⟨a,b⟩ := radial w
    simp only at a b
    omega
  · intro s i j hi hj eq
    obtain ⟨a,b⟩ := radial hi
    obtain ⟨c,d⟩ := radial hj
    simp only at a b c d
    exact Fin.ext (by omega)

/-- Radial depth forces an inverse budget bound, including movement zero. -/
theorem lower {m r b e : ℕ} (pos : 0 < b)
    (h : Feasible (graph N C).gauge (travel Edge) Set.univ m r b e) :
    0 < m ∧ N+1 ≤ m * (2*(r+e)+1) := by
  obtain ⟨S,size,cov⟩ := ((graph N C).budget m r e pos).mp h
  obtain ⟨s,hs,_⟩ := cov (0,0)
  exact ⟨(card_pos.mpr ⟨s,hs⟩).trans_le size,
    (capacity cov).trans (Nat.mul_le_mul_right _ size)⟩

/-- Stop at the query or spend the full movement allowance, whichever comes first. -/
def sample (r e : ℕ) (x : Cell N C) : Cell N C :=
  (⟨min x.1.val ((entry (r+e) (locate (r+e) x)).1.val + r),
    lt_of_le_of_lt (min_le_left ..) x.1.isLt⟩,x.2)

/-- The walk consists of successive radial increments with fixed sector.
The untraversed tail costs at most e in field variation. -/
theorem route (r e : ℕ) (x : Cell N C) :
    let s := entry (r+e) (locate (r+e) x)
    let y := sample r e x
    s ∈ starts N C (r+e) ∧ Walk Edge r s y ∧ Walk Edge e y x ∧
      y.1.val - s.1.val = min r (x.1.val % (r+e+1)) := by
  intro s y
  have h : s.1.val + x.1.val % (r+e+1) = x.1.val := offset _ _
  have z := Nat.mod_lt x.1.val (show 0 < r+e+1 by omega)
  have a : y.1.val = min x.1.val (s.1.val+r) := rfl
  exact ⟨mem_image_of_mem _ (mem_univ _),
    (inward s.1 y.1 x.2 (by omega)).more (by omega),
    (inward y.1 x.1 x.2 (by omega)).more (by omega), by omega⟩

/-- Bound for all radial and angular queries, with one paid sample. -/
theorem upper (N C r e : ℕ) :
    Feasible (graph N C).gauge (travel Edge) Set.univ
      ((N/(r+e+1)+1)*(C+1)) r 1 e := by
  apply ((graph N C).budget _ r e (by decide : 0 < 1)).mpr
  refine ⟨starts N C (r+e),size ..,fun x => ?_⟩
  obtain ⟨a,b,c,_⟩ := route r e x
  exact ⟨_,a,b.join c⟩

/-- Fixed installation and fixed radial tolerance cannot last indefinitely. -/
theorem escape (C m r e : ℕ) :
    ∃ N, ¬Feasible (graph N C).gauge (travel Edge) Set.univ m r 1 e := by
  refine ⟨m*(2*(r+e)+1),fun h => ?_⟩
  have := (lower (by decide) h).2
  omega

/-- The information threshold differs even at equal accuracy and equal
movement. Use a quarter-turn partition (four sectors) in the comparison. -/
theorem contrast (N r e m : ℕ) (enough : (N/(r+e+1)+1)*4 ≤ m)
    (small : m*(2*2^(r+e)) < 2^N) :
    Feasible (graph N 3).gauge (travel Edge) Set.univ m r 1 e ∧
    ¬Feasible (Strip.graph N).gauge (travel Strip.Edge) Set.univ m r 1 e := by
  exact ⟨relax _ _ (upper N 3 r e) enough le_rfl le_rfl le_rfl,
    fun h => small.not_ge (Strip.lower (by decide) h).2⟩

end Ring

end Incidence.Access
