module

public import CRT.Algebraic.Observation.FlagDecision

/-!
# The exact price of using the supplied sign at fair flips

Every nontrivial draw tree pays at its root. The two visible signs each
have mass a half. This forces either no query or at least half a draw
in expectation under the quarter quota. `optimalBlind` includes
asymmetric strategies of arbitrary finite depth.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

variable {d : ℕ}

private theorem root (P : Choice Code d) :
    (P.frequency = 0 ∨ P.frequency = 1) ∨ 1 ≤ P.coins := by
  cases P with
  | quit => simp [Choice.frequency,Choice.use,flat]
  | buy => simp [Choice.frequency,Choice.use,flat]
  | @toss k l r =>
    right
    apply (flat (d := k+1) 1).ge.trans
    apply monoMean
    intro u
    simp [Choice.bits]
    split <;> positivity

private theorem halves (g : Bool → ℝ) :
    (law fair).avg (fun s => g (blind s)) = (g true + g false)/2 := by
  simp [Law.avg,law,fair,World,Fintype.sum_prod_type,blind]
  ring

/-- Any use of the final query under this quota requires paying for
at least one root on a sign of probability one half. -/
theorem rootFee (P : Bool → Choice Code d) (ok : fits fair blind P) :
    (law fair).avg (demand blind P) = 0 ∨
      1/2 ≤ (law fair).avg (fun s => (P (blind s)).coins) := by
  have nonneg (b : Bool) : 0 ≤ (P b).coins := by
    unfold Choice.coins mean
    positivity
  unfold fits demand at ok
  unfold demand
  rw [halves (fun b => (P b).frequency)] at ok ⊢
  rw [halves (fun b => (P b).coins)]
  rcases root (P true) with h|h
  · rcases root (P false) with k|k
    · left
      rcases h with h|h <;> rcases k with k|k <;> linarith
    · right
      linarith [nonneg true]
  · right
    linarith [nonneg false]

/-- Once a quarter of the residual variance is worth at least half a draw,
no blind controller can undercut the fractional floor plus that draw cost.
A stop table may still prevent attainment. -/
theorem chargedFloor (a : Bias) (P : Bool → Choice Code d) (ok : fits a blind P)
    (v : ℝ) (unit : ∀ s, 1 - (coarse a s)^2 = v) (worth : 1/64 ≤ v) :
    3/4*v + 1/256 ≤ (law a).avg (variableCost blind P) := by
  let μ := law a
  let c := fun s => (P (blind s)).coins
  let g := fun s => (P (blind s)).error value (truth s) (target s)
  have e : μ.avg (variableCost blind P) = μ.avg g + (1/128)*μ.avg c := by
    simp only [Law.avg,variableCost,g,c,mul_add,sum_add_distrib,mul_sum]
    simp only [mul_left_comm (1/128 : ℝ)]
  have f : (1 - μ.avg (demand blind P))*v ≤ μ.avg g := by
    apply le_trans _ (Choice.floor μ blind P value truth target _ (blindPost a))
    change _ ≤ μ.loss target (coarse a) (demand blind P)
    have det : Determines blind (demand blind P) := (Choice.predictable P blind).2
    have post := blindPost a
    rw [Law.conditionalLoss post (variance post) det post.seen]
    have same : μ.loss (coarse a) (coarse a) (demand blind P) = 0 := by
      simp [Law.loss,Law.avg]
    rw [same,add_zero]
    simp only [unit,Law.avg,← mul_assoc,← sum_mul,mul_sub,mul_one,sum_sub_distrib,μ,(law a).total]
    exact le_rfl
  have z : 0 ≤ μ.avg c := sum_nonneg fun s _ => mul_nonneg (μ.pos s).le (by
    unfold c Choice.coins mean
    positivity)
  have q : (law fair).avg (demand blind P) = μ.avg (demand blind P) :=
    fixed fair a (fun t => (P t.1).frequency)
  have r : (law fair).avg c = μ.avg c := fixed fair a (fun t => (P t.1).coins)
  have cap : μ.avg (demand blind P) ≤ 1/4 := ok
  have h : (law fair).avg (demand blind P) = 0 ∨ 1/2 ≤ (law fair).avg c :=
    rootFee P (q.le.trans cap)
  rw [q,r] at h
  rw [e]
  rcases h with h|h
  · rw [h] at f
    linarith
  · nlinarith

/-- Combining query loss with the independent bit invoice gives a sharp
blind optimum, even for mixtures depending on the observed sign. -/
theorem optimalBlind (P : Bool → Choice Code d) (ok : fits fair blind P) :
    score fair 0 blind asymmetric ≤ score fair 0 blind P := by
  have b := chargedFloor fair P ok 1 (by intro s; norm_num [coarse,fair]) (by norm_num)
  unfold score
  rw [asymmetricBill.2.2]
  linarith

end Reliability

end Incidence.Transcript.Fair
