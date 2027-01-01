module

public import CRT.Algebraic.Observation.StripAtlas

/-!
# Counting fine queries despite lateral shortcuts

Measure horizontal displacement in units of one finest cell. A move
costs at most one current width and can at most double the next width.
`spread` sums that progression from the query end of any candidate path.
`lower` converts the resulting interval into an installation obstruction.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Strip

variable {N R : ℕ}

/-- Horizontal mesh width in finest cells. -/
def width (x : Cell N) := 2^(N-x.level)

/-- Physical left coordinate multiplied by the common denominator 2^N. -/
def left (x : Cell N) := x.col * width x

private theorem child {x y : Cell N} (h : Child x y) :
    width x = 2*width y ∧ left x ≤ left y ∧ left y ≤ left x + width y := by
  have e : N-x.level = N-y.level+1 := by have := y.cutoff; have := h.1; omega
  have w : width x = 2*width y := by unfold width; rw [e,pow_succ,Nat.mul_comm]
  refine ⟨w,?_⟩
  unfold left
  rw [w,← Nat.mul_assoc]
  have := h.2
  constructor
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The same local comparison covers lateral, coarsening and refining steps. -/
theorem localWidth {x y : Cell N} (h : Edge x y) :
    width y ≤ 2*width x ∧ left x ≤ left y + width x ∧ left y ≤ left x + width x := by
  rcases h with a|a|⟨e,u,v⟩
  · obtain ⟨w,b,c⟩ := child a
    omega
  · obtain ⟨w,b,c⟩ := child a
    omega
  · have w : width y = width x := by simp [width,e]
    unfold left
    rw [w,← Nat.succ_mul,← Nat.succ_mul]
    exact ⟨by omega,Nat.mul_le_mul_right _ u,Nat.mul_le_mul_right _ v⟩

/-- Sharp geometric sum in the initial scale. No monotonicity of levels
on the path is required. -/
theorem spread {x y : Cell N} (h : Walk Edge R x y) :
    left x + width x ≤ left y + 2^R * width x ∧
    left y + width x ≤ left x + 2^R * width x := by
  induction h with
  | stay r x =>
    have p := Nat.mul_le_mul_right (width x) (show 1 ≤ 2^r from Nat.one_le_two_pow)
    omega
  | @step r x u y a _ ih =>
    obtain ⟨w,l,t⟩ := localWidth a
    have m := Nat.mul_le_mul_left (2^r - 1) w
    have p : 1 ≤ 2^r := Nat.one_le_two_pow
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at m
    have b := Nat.mul_le_mul_right (2*width x) p
    rw [pow_succ,Nat.mul_assoc]
    omega

/-- All finest sites are valid, including the last column. -/
def fine (i : Fin (2^N)) : Cell N := ⟨N,i.val,le_rfl,i.isLt⟩

private theorem offsets (s : Cell N) (i : Fin (2^N)) (p : Walk Edge R s (fine i)) :
    i.val+1 ≤ left s + 2^R ∧ left s + 1 ≤ i.val + 2^R := by
  simpa [fine,left,width] using spread (p.flip sym)

/-- The last band alone forces this inverse tradeoff for every cover.
In particular the exponent lost is R, even with horizontal edges. -/
theorem capacity (S : Finset (Cell N)) (h : Cover Edge S R) :
    2^N ≤ S.card * (2*2^R) := by
  apply count S (fun s i => Walk Edge R s (fine i)) (fun i => h _)
    (fun s i => i.val + 2^R - left s)
  · intro s i p
    obtain ⟨a,b⟩ := offsets s i p
    omega
  · intro s i j hi hj eq
    obtain ⟨a,b⟩ := offsets s i hi
    obtain ⟨c,d⟩ := offsets s j hj
    exact Fin.ext (by omega)

/-- Applies even if a different policy is chosen after seeing each query. -/
theorem lower {m r b e : ℕ} (pos : 0 < b)
    (h : Feasible (graph N).gauge (travel Edge) Set.univ m r b e) :
    0 < m ∧ 2^N ≤ m * (2*2^(r+e)) := by
  obtain ⟨S,size,cov⟩ := ((graph N).budget m r e pos).mp h
  obtain ⟨s,hs,_⟩ := cov (root N)
  exact ⟨(card_pos.mpr ⟨s,hs⟩).trans_le size,
    (capacity S cov).trans (Nat.mul_le_mul_right _ size)⟩

/-- No fixed three budgets (installation, movement and error) serve all
cutoffs, even allowing a different installation at each cutoff. -/
theorem escape (m r e : ℕ) :
    ∃ N, ¬Feasible (graph N).gauge (travel Edge) Set.univ m r 1 e := by
  let N := m * (2*2^(r+e))
  exact ⟨N,fun h => (Nat.lt_two_pow_self (n := N)).not_ge (lower (by decide) h).2⟩

end Strip

end Incidence.Access
