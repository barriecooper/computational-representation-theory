module

public import CRT.Algebraic.Observation.RingService
public import CRT.Representations.Feedback.ShiftCorner

/-!
# Changing levels and legal moves

`Ring.change` transfers an arbitrary service to a different cutoff.
Clipping to a smaller mesh does not increase the error cap.
`jumpThreshold` fixes the variation class and changes access instead.
`corner` tests a genuinely directed dependency with external starts.
-/

@[expose] public section

namespace Incidence.Access

open Finset Dirichlet
open scoped Classical

namespace Ring

variable {N M C : ℕ}

/-- Retain the sector and clip only at the last available level. -/
def clip (M : ℕ) (x : Cell N C) : Cell M C :=
  (⟨min x.1.val M,Nat.lt_succ_of_le (min_le_right ..)⟩,x.2)

/-- Clipping preserves legal steps, including lateral wrap and collapsed edges. -/
theorem clipStep (M : ℕ) (x y : Cell N C) (a : Edge x y) :
    Walk Edge 1 (clip M x) (clip M y) := by
  refine .step ?_ (.stay 0 _)
  rcases a with ⟨eq,h,k⟩|⟨eq,h⟩
  · exact .inl ⟨eq,by simp only [clip]; omega,by simp only [clip]; omega⟩
  · exact .inr ⟨Fin.ext (by simp [clip,eq]),h⟩

/-- Transfer service across cutoffs without provisioning more starts.
In particular when going back to a smaller mesh, M-N is zero. -/
theorem change (M : ℕ) {m r b e : ℕ} (pos : 0 < b)
    (h : Feasible (graph N C).gauge (travel Edge) Set.univ m r b e) :
    Feasible (graph M C).gauge (travel Edge) Set.univ m r 1 (↑(M-N+e) : ℝ) := by
  have round (x : Cell M C) : Walk Edge (M-N) x (clip M (clip N x)) := by
    let t := (clip M (clip N x)).1
    have a : t.val = min (min x.1.val N) M := rfl
    exact ((inward t x.1 x.2 (by omega)).flip sym).more (by omega)
  have t := (graph N C).compare (graph M C) (clip M) (clip N) 1 (M-N)
    (clipStep M) round pos h
  rw [one_mul,one_mul] at t
  exact t

end Ring

variable {X : Type}

/-- A paid random-access instruction augments local moves at price L. -/
def jump (E : X → X → Prop) (L : ℕ) : Network X where
  can r s y := Walk E r s y ∨ L ≤ r
  more h p := p.imp (fun w => w.more h) (fun a => a.trans h)

/-- At and above the tariff a single start serves the entire domain
exactly. Below the tariff the original comparison is unchanged. -/
theorem jumpThreshold (G : Graph X) (root : X) (L r : ℕ) :
    Feasible G.gauge (jump G.edge L) Set.univ 1 r 1 0 ↔
      L ≤ r ∨ Feasible G.gauge (travel G.edge) Set.univ 1 r 1 0 := by
  rw [install _ _ _ _ _ (by decide : 0 < 1),install _ _ _ _ _ (by decide : 0 < 1)]
  by_cases h : L ≤ r
  · refine ⟨fun _ => Or.inl h,fun _ => ⟨{root},by simp,fun x _ => ?_⟩⟩
    exact ⟨root,by simp,x,Or.inr h,(G.gauge.self x).le⟩
  · simp [Patch,jump,travel,h]

open DiagonalShift

/-- A forward move along the open shift must actually come from the
predecessor. At the boundary a self step merely waits. -/
def forward {n : ℕ} (a b : Site n) := prev b = a

private theorem bound {n r : ℕ} {x y : Site n} (w : Walk forward r x y) :
    depth y ≤ depth x + r := by
  induction w with
  | stay => omega
  | @step r x u y h _ ih =>
    have z : depth x = depth u - 1 := by
      rw [← show prev u = x from h]
      exact (remaining u 1).1
    omega

/-- Reversing the *search order* builds a legal forward path from
the named source. The traversal cannot be reversed as an access right. -/
theorem fromBoundary {n : ℕ} (x : Site n) (r : ℕ) :
    Walk forward r (traceBack x r) x := by
  induction r generalizing x with
  | zero => exact .stay ..
  | succ r ih => exact (ih (prev x)).join (.step rfl (.stay 0 _))

/-- For an independent field, assume the variation distance separates
sites. Exact recovery from the depth-zero starts requires and suffices
to travel the cutoff depth. An arbitrary positive read cap gives the same test. -/
theorem corner (N r b : ℕ) (pos : 0 < b) (d : Gauge (Site (N+1)))
    (sep : ∀ x y, d.d x y ≤ 0 → x = y) :
    Serves d (travel forward) Set.univ (univ.filter fun s => depth s = 0) r b 0 ↔
      N ≤ r := by
  rw [service _ _ _ _ _ pos]
  constructor
  · intro h
    let x : Site (N+1) := (Fin.last N,Fin.last N)
    obtain ⟨s,hs,y,w,near⟩ := h x trivial
    have a := bound w
    rw [← sep x y near,(mem_filter.mp hs).2] at a
    simpa [x,depth] using a
  · intro h x _
    have a := (remaining x r).1
    have b' : depth x ≤ r := (min_le_left ..).trans
      ((Nat.le_of_lt_succ x.1.isLt).trans h)
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,a.trans (Nat.sub_eq_zero_of_le b')⟩,
      x,fromBoundary x r,(d.self x).le⟩

end Incidence.Access
