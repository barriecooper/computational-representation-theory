module

public import CRT.Algebraic.Observation.PrefixScan

/-!
# The second query at the intermediate cap

To pass half completion on one active tape, either pay for noise
before all six target reads or ask a second question on both branches.
The count bound applies to repeated and wasted queries as well.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity.Paid
open Finset

open Fair
variable {d n : ℕ} {I : Type}

variable (a : Tilt)

private theorem point (t : Reader 6) (b k : ℝ)
    (h : ∀ s : State 6, b + k * ((t.process a).M t.depth s)^2 ≤ t.count (fine s)) :
    b + k * t.finish a ≤ expense a fine t := by
  unfold Tree.finish expense Law.avg
  conv_lhs => lhs; rw [← one_mul b,← (a.dist 6).total,sum_mul]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [mul_left_comm k,← mul_add]
  exact mul_le_mul_of_nonneg_left (h s) ((a.dist 6).pos s).le

private theorem noise (l r : Reader 6) :
    let t := Tree.ask none l r
    1 + 6 * t.finish a ≤ expense a fine t := by
  let t := Tree.ask none l r
  apply point
  intro s
  rw [Tree.indicator]
  split
  · next h =>
    let u := if fine s none then l else r
    have ok : u.complete u.depth s := by
      intro i
      have hi := h i
      change some i ∈ t.asked t.depth (fine s) at hi
      unfold Tree.asked Tree.history at hi ⊢
      rw [List.take_of_length_le (u.bounded _)]
      rw [List.take_of_length_le (t.bounded _)] at hi
      cases b : fine s none <;> simp [t,Tree.logbook,u,b] at hi ⊢ <;> exact hi
    have c : t.count (fine s) = u.count (fine s) + 1 := by
      cases b : fine s none <;> simp [Tree.count,t,Tree.logbook,u,b]
    change _ ≤ (t.count (fine s) : ℝ)
    rw [c,Nat.cast_add,Nat.cast_one]
    have z : (6:ℝ) ≤ u.count (fine s) := by exact_mod_cast (u.necessary _ _ ok).1
    linarith
  · simp [Tree.count,Tree.logbook]

private theorem early (t : Reader 6) (i : Fin 6)
    (miss : ∀ s : State 6, ¬ t.complete t.depth s ∨
      ¬ t.complete t.depth (flip i false s)) : t.finish a ≤ 1/2 := by
  let g := fun s => ((t.process a).M t.depth s)^2
  let v := fun s => (a.dist 6).mass s * g s
  have e : (∑ s, v (flip i false s)) = ∑ s, v s :=
    Equiv.sum_comp (involution i false).toPerm v
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  change (∑ s, v s) * 2 ≤ _
  rw [mul_two,← (a.dist 6).total]
  conv_lhs => lhs; rw [← e]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have w : (a.dist 6).mass (flip i false s) = (a.dist 6).mass s := rfl
  simp only [v,w,g,Tree.indicator]
  rcases miss s with h|h <;> rw [ite_eq_right h] <;> split <;> simp [(a.dist 6).pos s |>.le]

/-- The intermediate obstruction on a single deterministic tape.
The tilted error bit remains a legal first question. -/
theorem second (t : Reader 6) (h : expense a fine t ≤ 4) : t.finish a ≤ 1/2 := by
  by_cases both : ∀ s, 2 ≤ t.count (fine s)
  · have k : 2 + 4 * t.finish a ≤ expense a fine t := by
      apply point
      intro s
      rw [Tree.indicator]
      split
      · next hit =>
        have z : (6:ℝ) ≤ t.count (fine s) := by exact_mod_cast (t.necessary _ _ hit).1
        linarith
      · have z : (2:ℝ) ≤ t.count (fine s) := by exact_mod_cast both s
        linarith
    linarith
  push Not at both
  obtain ⟨s,hs⟩ := both
  cases t with
  | leaf q => have r := (one a (by decide : 2 ≤ 6) (.leaf q)).2.1
              simp [active] at r; linarith
  | ask j l r =>
    cases j with
    | none => linarith [noise a l r]
    | some i =>
      apply early a _ i
      intro x
      by_contra! p
      have u := (Tree.necessary _ _ _ p.1).1
      have v := (Tree.necessary _ _ _ p.2).1
      cases b : s.1 i <;> cases c : x.1 i <;>
        cases l <;> cases r <;>
        simp [Tree.count,Tree.logbook,flip,fine,b,c] at hs u v

/-- Four tapes with four total expected reads can complete at most half a scan
in unnormalised units. -/
theorem four (f : Tape d → Reader 6) (h : cost a fine f ≤ 4) :
    reward a fine f ≤ 1/2 := by
  obtain ⟨g,p,c⟩ := band a (by decide) f
  by_cases k : 2 ≤ (starts f).card
  · have z : (2:ℝ) ≤ (starts f).card := by exact_mod_cast k
    norm_num at c
    linarith
  have z : ((starts f).card : ℝ) ≤ 1 := by exact_mod_cast (show (starts f).card ≤ 1 by omega)
  have m : ((starts f).card : ℝ) =
      ∑ u, (if active (f u) then (1:ℝ) else 0) := by simp [starts]
  apply g.trans
  apply le_trans _ (show ((starts f).card : ℝ) / 2 ≤ 1/2 by linarith)
  rw [m,sum_div]
  apply sum_le_sum
  intro u _
  have e : expense a fine (f u) ≤ 4 := by
    apply le_trans _ h
    apply single_le_sum _ (mem_univ u)
    intro w _
    unfold expense Law.avg
    apply sum_nonneg
    intro s _
    exact mul_nonneg ((a.dist 6).pos s).le (Nat.cast_nonneg _)
  have q := (one a (by decide : 2 ≤ 6) (f u)).2.1
  split <;> rename_i b
  · exact second a _ e
  · simp [b] at q; linarith

end Incidence.Transcript.Parity.Paid
