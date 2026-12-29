module

public import CRT.Algebraic.Observation.ParityHistory

/-! # The price of a stopped parity innovation

The realized variation is exactly the completion indicator. Substituting
this in the stopped integral identity charges n reads per unit of gain.
The bound holds before averaging over any independent random seed.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset Law.Stream
variable {n : ℕ} {I : Type}

/-- Mean number of actual reads for one fixed purchase and reader. -/
def expense (a : Tilt) (o : State n → I → Bool) (t : Tree I) :=
  (a.dist n).avg (fun s => (t.count (o s) : ℝ))

/-- Expected squared loss of a fixed legal reader. -/
def loss (a : Tilt) (o : State n → I → Bool) (t : Tree I) :=
  (a.dist n).risk target (t.run ∘ o)

namespace Tree
variable (t : Tree (Option (Fin n))) (a : Tilt)

/-- The realized variation through this step is the squared posterior.
Only the first completion can produce a nonzero difference. -/
theorem variation (hn : 0 < n) (s : State n) (d : ℕ) :
    (∑ k ∈ range d, (live (t.count ∘ fine) k s)^2 * ((t.process a).diff k s)^2) =
    ((t.process a).M d s)^2 := by
  induction d with
  | zero =>
    rw [t.incomplete a 0 s (fun h => by have := (t.necessary 0 s h).2; omega)]
    simp
  | succ d ih =>
    rw [sum_range_succ,ih]
    simp only [diff,Pi.sub_apply,live,Function.comp_apply]
    split
    · by_cases h : t.complete d s
      · have next : t.complete (d+1) s := by
          intro i
          have m := h i
          simp only [asked,history,List.map_take] at m ⊢
          exact List.take_subset_take_left _ (Nat.le_succ _) m
        rw [t.revealed a d s h,t.revealed a (d+1) s next]
        ring
      · rw [t.incomplete a d s h]; ring
    · next e => rw [t.padded a d s (by omega)]; ring

/-- Expected information paid for by this particular tree. -/
def finish (t : Tree (Option (Fin n))) (a : Tilt) :=
  (a.dist n).avg (fun s => ((t.process a).M t.depth s)^2)

open Classical in
/-- This squared posterior is exactly the event of a completed scan. -/
theorem indicator (s : State n) :
    ((t.process a).M t.depth s)^2 = if t.complete t.depth s then (1:ℝ) else 0 := by
  split
  · next h => rw [t.revealed a _ _ h,unit]
  · next h => rw [t.incomplete a _ _ h]; norm_num

/-- The gain cannot exceed completion probability. The gap is the
expected squared error of the leaf code relative to the final posterior. -/
theorem accounting (hn : 0 < n) :
    loss a fine t + t.finish a =
      1 + (a.dist n).risk ((t.process a).M t.depth) (t.run ∘ fine) := by
  have ok : Determines ((t.process a).obs t.depth) (t.run ∘ fine) :=
    fun x y e => (t.halt _ (fine x) (fine y) (t.bounded _) e).2
  have h := (t.process a).stopped (t.predictable a) (t.padded a) t.depth ok
  have first : (t.process a).M 0 = 0 := funext fun s =>
    t.incomplete a 0 s (fun e => by have := (t.necessary 0 s e).2; omega)
  simp only [t.variation a hn,first,a.blind] at h
  exact h

/-- Even adaptive completion needs all n distinct addresses. -/
theorem completionCost : (n : ℝ) * t.finish a ≤ expense a fine t := by
  unfold finish expense Law.avg
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  simp only [t.indicator]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
  split
  · next h => rw [mul_one]; exact_mod_cast (t.necessary _ _ h).1
  · simp

/-- Universal gain bound used for convex mixtures. -/
theorem gainBound (hn : 0 < n) :
    (n : ℝ) * (1 - loss a fine t) ≤ expense a fine t := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) (t.completionCost a)
  linarith [t.accounting a hn,(a.dist n).nonneg ((t.process a).M t.depth) (t.run ∘ fine)]

/-- A deterministic reader spending at most one read in expectation
cannot put a second query on any realized path. -/
theorem single {J : Type} (u : Tree J) (o : State n → J → Bool)
    (b : expense a o u ≤ 1) (s : State n) : u.count (o s) ≤ 1 := by
  cases u with
  | leaf => simp [count,logbook]
  | ask i l r =>
    let w := Tree.ask i l r
    by_contra! bad
    have h : (∑ x, (a.dist n).mass x) < expense a o w := by
      apply sum_lt_sum
      · intro x _
        have v : 1 ≤ w.count (o x) := by simp [w,count,logbook]
        exact le_mul_of_one_le_right ((a.dist n).pos x).le (by change (1:ℝ) ≤ (w.count (o x) : ℝ); exact_mod_cast v)
      · exact ⟨s,mem_univ _,lt_mul_of_one_lt_right ((a.dist n).pos s) (by change (1:ℝ) < (w.count (o s) : ℝ); exact_mod_cast bad)⟩
    rw [(a.dist n).total] at h
    exact b.not_gt h

/-- At one expected read deterministic fine decoding cannot improve on zero. -/
theorem deterministic (hn : 2 ≤ n) (b : expense a fine t ≤ 1) :
    1 ≤ loss a fine t := by
  have z : t.finish a = 0 := by
    apply sum_eq_zero
    intro s _
    have miss : ¬ t.complete t.depth s := by
      intro h
      have := (t.necessary _ _ h).1
      have := single a t fine b s
      omega
    simp only [t.incomplete a _ _ miss]
    ring
  linarith [t.accounting a (by omega),(a.dist n).nonneg ((t.process a).M t.depth) (t.run ∘ fine)]

end Tree
end Incidence.Transcript.Parity
