module

public import CRT.Algebraic.Observation.FlagProtocol

/-!
# The invoice and the all-reader obstruction

Start from the path identities in FlagProtocol. Monitor the mean exact
query quota separately from the score. `constantFloor` allows completely
different coin programmes at histories with the same residual variance.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

variable {d : ℕ} {T : Type}

/-- Executed query probability conditional on the state. -/
def demand (o : World → T) (P : T → Choice Code d) (s : World) :=
  (P (o s)).frequency

/-- Variable score per state. The fair bit charge is paid even on branches
with poor final estimates. -/
def variableCost (o : World → T) (P : T → Choice Code d) (s : World) :=
  (P (o s)).error value (truth s) (target s) + 1/128 * (P (o s)).coins

/-- Quota per service, averaged after the initial package decision. -/
def fits (a : Bias) (o : World → T) (P : T → Choice Code d) :=
  (law a).avg (demand o P) ≤ 1/4

/-- Initial read, terminal table lookup and emission each cost one.
The package fee is separate from all executed random instructions. -/
def score (a : Bias) (fee : ℝ) (o : World → T) (P : T → Choice Code d) :=
  3 + fee + (law a).avg (variableCost o P)

/-- Nonnegativity permits multiplicative comparison without bounding tree depth. -/
theorem costPos (o : World → T) (P : T → Choice Code d) (s : World) :
    0 ≤ variableCost o P s := by
  unfold variableCost Choice.error Choice.coins mean
  positivity

/-- The joint distribution of all visible initial responses is independent
of the tilt. In particular the same query rule stays feasible. -/
theorem fixed (a b : Bias) (g : Bool × Bool → ℝ) :
    (law a).avg (fun s => g (flag s)) = (law b).avg (fun s => g (flag s)) := by
  simp [Law.avg,law,flag,World,Fintype.sum_prod_type]
  ring

/-- All legal readers face the fractional residual floor. This statement
still retains their bit charges on the right-hand side. -/
theorem bound (a : Bias) (o : World → T) (P : T → Choice Code d)
    (m : World → ℝ) (h : (law a).Projection o target m) :
    (law a).loss target m (demand o P) ≤ (law a).avg (variableCost o P) :=
  Choice.freeBound _ _ _ _ _ _ _ h _ (by norm_num)

/-- A constant conditional variance fixes the best possible loss as a
function of total quota alone, even with sign-dependent allocation. -/
theorem constantFloor (a : Bias) (o : World → T) (P : T → Choice Code d)
    (m : World → ℝ) (h : (law a).Projection o target m) (v : ℝ)
    (constant : ∀ s, 1 - (m s)^2 = v) :
    (1-(law a).avg (demand o P))*v ≤ (law a).avg (variableCost o P) := by
  apply le_trans _ (bound a o P m h)
  have det : Determines o (demand o P) := (Choice.predictable P o).2
  rw [Law.conditionalLoss h (variance h) det h.seen]
  change _ ≤ (law a).avg (fun s => (1-demand o P s)*(1-(m s)^2)) +
    (law a).loss m m (demand o P)
  have eq : (law a).loss m m (demand o P) = 0 := by simp [Law.loss,Law.avg]
  rw [eq,add_zero]
  simp only [constant,Law.avg]
  simp only [← mul_assoc,← sum_mul,mul_sub,mul_one,sum_sub_distrib,(law a).total]
  exact le_rfl

/-- With reliable ordinary readings the blind residual variance is 55/64. -/
theorem blindFloor (P : Bool → Choice Code d) (ok : fits reliable blind P) :
    165/256 ≤ (law reliable).avg (variableCost blind P) := by
  have e := constantFloor reliable blind P _ (blindPost reliable) (55/64)
    (by intro s; unfold coarse sign; split <;> norm_num [reliable])
  unfold fits at ok
  linarith

/-- At fair flips no enhanced policy can win more than its mean query rate,
even if it receives the coins free. -/
theorem flagFloor (P : Bool × Bool → Choice Code d) :
    1 - (law fair).avg (demand flag P) ≤ (law fair).avg (variableCost flag P) := by
  simpa using constantFloor fair flag P _ (flagPost fair) 1
    (by intro s; norm_num [fine,fair])

end Reliability

end Incidence.Transcript.Fair
