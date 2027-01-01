module

public import CRT.Representations.Feedback.MovingFrame

/-!
# Approaching the dyadic corner

At (i,t) the physical coordinates are (2⁻ⁱ,1−2⁻ᵗ). Integer denominators
avoid roundoff. `ray` certifies a constant spatial to remaining-time ratio.
`escape` contrasts directed search from a supplied level pair with indexed
boundary access. Nothing assumes that a physical input includes its levels.
-/

@[expose] public section

namespace Incidence.DiagonalShift

open Finset OwnerCost
open scoped Classical

variable {n : ℕ}

/-- Remaining directed steps to the first independent input on this path. -/
def depth (x : Site n) := min x.1.val x.2.val

/-- Subtract the smaller level from both. Return an actual external address. -/
def source (x : Site n) : Site n :=
  (⟨x.1.val - depth x,by omega⟩,⟨x.2.val - depth x,by omega⟩)

/-- Two truncated differences give the same constant-work lookup. -/
theorem direct (x : Site n) :
    (source x).1.val = x.1.val - x.2.val ∧
    (source x).2.val = x.2.val - x.1.val := by
  simp only [source,depth]
  omega

/-- The signed (offset) input address survives the jump, not just its residue. -/
theorem origin (x : Site n) : prev (source x) = source x ∧ path (source x) = path x := by
  have a : (source x).1.val = 0 ∨ (source x).2.val = 0 := by
    obtain ⟨h,g⟩ := direct x
    omega
  refine ⟨ite_eq_left a, Fin.ext ?_⟩
  simp only [path,source,depth]
  omega

/-- A boundary lookup obtains the same visible value in every tagged
history. It need not recover an unqueried gate's choice. -/
theorem indexed {W : Type} (v : Fin (2*n) → W) (tag : Site n → Bool) (x : Site n) :
    (history v tag).vertex () (source x) = (history v tag).vertex () x :=
  congrArg v (origin x).2

/-- Ratio equality with the physical source, cross multiplied in exact integers. -/
theorem ray (x : Site n) :
    (2:ℕ)^x.2.val * 2^(source x).1.val = 2^(source x).2.val * 2^x.1.val := by
  rw [← pow_add,← pow_add]
  congr 1
  obtain ⟨h,g⟩ := direct x
  omega

/-- A traversal can only take one preceding edge per round. Pad at a source. -/
def traceBack (x : Site n) : ℕ → Site n
  | 0 => x
  | r+1 => traceBack (prev x) r

/-- Each step uses one mesh level in each direction until the boundary. -/
theorem remaining (x : Site n) (r : ℕ) :
    depth (traceBack x r) = depth x - r ∧ path (traceBack x r) = path x := by
  induction r generalizing x with
  | zero => simp [traceBack]
  | succ r ih =>
    have step : depth (prev x) = depth x - 1 := by
      simp only [depth,prev]
      split
      · omega
      · change min (x.1.val - 1) (x.2.val - 1) = _
        omega
    rw [traceBack,(ih (prev x)).1,step,(ih (prev x)).2,same]
    exact ⟨by omega,rfl⟩

/-- At exactly this depth, or later, the traversal agrees with the indexed lookup. -/
theorem reached (x : Site n) (r : ℕ) : traceBack x r = source x ↔ depth x ≤ r := by
  obtain ⟨a,b⟩ := remaining x r
  obtain ⟨c,d⟩ := origin x
  constructor
  · intro e
    have z : depth (source x) = 0 := by simp only [depth,source]; omega
    rw [e,z] at a
    omega
  · intro h
    have zero : depth (traceBack x r) = 0 := by omega
    apply boundary_injective _ c (b.trans d.symm)
    apply ite_eq_left
    unfold depth at zero
    omega

/-- The common budget for all queries is exactly the last level.
Increasing the cutoff by one defeats any previous tight neighbour cap. -/
theorem escape (N r : ℕ) :
    (∀ x : Site (N+1), traceBack x r = source x) ↔ N ≤ r := by
  constructor
  · intro h
    simpa [depth] using (reached _ r).mp (h (Fin.last N,Fin.last N))
  · exact fun h x => (reached _ _).mpr ((min_le_left ..).trans
      ((Nat.le_of_lt_succ x.1.isLt).trans h))

/-- A second, stationary time edge changes moving column in every
nontrivial modulus. Straightening the shift did not straighten a stencil. -/
theorem secondEdge (n : ℕ) [NeZero n] (big : 1 < n) (i : Fin n) :
    cyclic (i,1) ≠ cyclic (i,0) := by
  intro h
  have e : (1 : Fin n) = 0 := sub_right_inj.mp h
  have := congrArg Fin.val e
  simp [Nat.mod_eq_of_lt big] at this

end Incidence.DiagonalShift
