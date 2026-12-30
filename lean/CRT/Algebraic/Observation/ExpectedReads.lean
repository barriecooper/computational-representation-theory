module

public import CRT.Algebraic.Observation.Completion

/-! # Buying a chance to finish a scan

After fixing one presentation, close the attainable cost and loss
pairs under finite independent binary lotteries if permitted. The
fixed emission is outside the lottery, including its zero-read arm.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Parity
open Finset
variable {n : ℕ} {I : Type}

/-- Whether independent finite randomization is allowed after purchase. -/
inductive Policy
  | fixed
  | lottery

/-- A realized pair of expected reads and expected loss. The bias is
a constant. Both arms use the same law and the same purchase. -/
inductive Outcome (a : Tilt) (o : State n → I → Bool) (mode : Policy) : ℝ → ℝ → Prop
  | tree (t : Tree I) : Outcome a o mode (expense a o t) (loss a o t)
  | mix {c d u v : ℝ} (allow : mode = .lottery) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1)
      (left : Outcome a o mode c u) (right : Outcome a o mode d v) :
      Outcome a o mode (p*c + (1-p)*d) (p*u + (1-p)*v)

/-- Best loss at a specified mean read allowance, with actual attainment. -/
structure Minimum (a : Tilt) (o : State n → I → Bool) (mode : Policy) (r v : ℝ) : Prop where
  /-- An affordable strategy. -/
  attain : ∃ c ≤ r, Outcome a o mode c v
  /-- Every competing strategy with this purchase pays at least v. -/
  lower : ∀ c u, c ≤ r → Outcome a o mode c u → v ≤ u

namespace Tilt
variable (a : Tilt) {mode : Policy}

/-- A zero leaf spends no reads. It still occupies the paid output slot. -/
theorem noRead (o : State n → I → Bool) : Outcome a o mode 0 1 := by
  have h : loss a o (.leaf .zero) = 1 := a.blind n
  have z : expense a o (.leaf .zero) = 0 := by
    simp [expense,Law.avg,Tree.count,Tree.logbook]
  rw [← h,← z]
  exact .tree _

/-- Deterministic optimum when just one read is funded in expectation. -/
theorem fixedPrice (hn : 2 ≤ n) : Minimum a (@fine n) .fixed 1 1 := by
  refine ⟨⟨0,zero_le_one,a.noRead _⟩,?_⟩
  intro c u h e
  cases e with
  | tree t => exact t.deterministic a hn h
  | mix m => cases m

/-- The all-tree resource inequality is affine in cost and loss,
hence survives any finite independent lottery. -/
theorem affineBound (hn : 0 < n) {c u : ℝ} (e : Outcome a (@fine n) mode c u) :
    0 ≤ u ∧ (n : ℝ) * (1-u) ≤ c := by
  induction e with
  | tree t => exact ⟨(a.dist n).nonneg _ _,t.gainBound a hn⟩
  | mix _ p lo hi _ _ left right =>
    have q := sub_nonneg.mpr hi
    exact ⟨add_nonneg (mul_nonneg lo left.1) (mul_nonneg q right.1),by
      linarith only [mul_le_mul_of_nonneg_left left.2 lo,mul_le_mul_of_nonneg_left right.2 q]⟩

private theorem scanPair (n : ℕ) : ∃ c ≤ (n : ℝ), Outcome a (@fine n) .lottery c 0 := by
  obtain ⟨t,d,h⟩ := scan n
  have z : loss a fine t = 0 := ((a.dist n).zero_iff _ _).mpr h.symm
  refine ⟨expense a fine t,?_,z ▸ Outcome.tree t⟩
  calc
    _ ≤ ∑ s, (a.dist n).mass s * (n : ℝ) := by
      unfold expense Law.avg
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ ((a.dist n).pos s).le
      change (t.count (fine s) : ℝ) ≤ n
      exact_mod_cast (t.bounded (fine s)).trans_eq d
    _ = _ := by rw [← sum_mul,(a.dist n).total,one_mul]

/-- The optimal completion probability is the funded fraction of a
scan, capped at one. A lottery between a scan and zero reads attains it. -/
theorem lotteryPrice (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    Minimum a (@fine n) .lottery r (1 - min 1 (r / n)) := by
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  let p := min 1 (r / n)
  have lo : 0 ≤ p := le_min zero_le_one (div_nonneg hr N.le)
  have hi : p ≤ 1 := min_le_left _ _
  constructor
  · obtain ⟨c,hc,t⟩ := a.scanPair n
    have e := Outcome.mix rfl p lo hi t (a.noRead fine)
    simp only [mul_zero,mul_one,add_zero,zero_add] at e
    exact ⟨p*c,(mul_le_mul_of_nonneg_left hc lo).trans
      ((le_div_iff₀ N).mp (min_le_right 1 (r / n))),e⟩
  intro c u h e
  have g := a.affineBound hn e
  have b : 1-u ≤ min 1 (r / n) := le_min (by linarith [g.1])
    ((le_div_iff₀ N).mpr (by rw [mul_comm]; exact g.2.trans h))
  linarith

end Tilt
end Incidence.Transcript.Parity
