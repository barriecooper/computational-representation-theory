module

public import CRT.Algebraic.Observation.SignSaving
public import CRT.Algebraic.Observation.FlagValue

/-!
# Optimise the competing blind purchase separately

Even comparing to a free lottery suffices to prove the package switch.
Here `bestReliableBlind` prices the best legal blind policy itself.
It uses the sign to break the allocation tie and emits the posterior
at the reliable law on every unqueried branch.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

/-- Keep the one-bit allocation and change the stop table to ±3/8. -/
def calibrated (s : Bool) : Choice Code 1 :=
  if s then .toss (.buy exactCode) (.quit (some (s,0))) else .quit (some (s,0))

/-- A reachable blind optimum including the half-draw charge. -/
theorem calibratedBill :
    (law reliable).avg (demand blind calibrated) = 1/4 ∧
    (law reliable).avg (variableCost blind calibrated) = 165/256 + (1/2)/128 := by
  norm_num [Law.avg,demand,variableCost,law,reliable,World,Fintype.sum_prod_type,blind,
    calibrated,Choice.frequency,Choice.coins,Choice.error,Choice.use,Choice.bits,Choice.out,
    fork,pushBit,flat,value,exactCode,sign,truth,target]

/-- Tie-breaking by sign saves coin cost even with nonzero posteriors. -/
theorem bestReliableBlind {d : ℕ} (P : Bool → Choice Code d) (ok : fits reliable blind P) :
    score reliable 0 blind calibrated ≤ score reliable 0 blind P := by
  have b := chargedFloor reliable P ok (55/64)
    (by intro s; unfold coarse sign; split <;> norm_num [reliable]) (by norm_num)
  unfold score
  rw [calibratedBill.2]
  linarith

end Reliability

end Incidence.Transcript.Fair
