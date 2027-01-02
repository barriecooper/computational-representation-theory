module

public import CRT.Algebraic.Observation.QueryInvoice

/-!
# Three paid implementations

The flag strategy attains the fractional optimum in the reliable law.
The two blind strategies buy the same mean number of queries, with
different actual draw counts. The sign is available before any toss.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

/-- Buy precisely on the exceptional cell. Use the ordinary posterior elsewhere. -/
def direct (h : Bool × Bool) : Choice Code 0 :=
  if h.2 then .buy exactCode else .quit (some (h.1,1))

/-- Blind quarter lottery. A first failure terminates the draw loop. -/
def lazyQuarter (_ : Bool) : Choice Code 2 :=
  .toss (.toss (.buy exactCode) (.quit none)) (.quit none)

/-- Spend a single bit on just the positive sign. -/
def asymmetric (s : Bool) : Choice Code 1 :=
  if s then .toss (.buy exactCode) (.quit none) else .quit none

/-- The direct strategy meets the cap and makes no draw. -/
theorem directBill :
    (law reliable).avg (demand flag direct) = 1/4 ∧
    (law reliable).avg (variableCost flag direct) = 9/16 := by
  norm_num [Law.avg,demand,variableCost,law,reliable,World,Fintype.sum_prod_type,flag,
    direct,Choice.frequency,Choice.coins,Choice.error,Choice.use,Choice.bits,Choice.out,
    flat,value,exactCode,sign,truth,target]

/-- A fair tape selects each visited child with probability one half.
The unused suffix has no fee on the first failure branch. -/
theorem lazyBill :
    (law fair).avg (demand blind lazyQuarter) = 1/4 ∧
    (law fair).avg (fun s => (lazyQuarter (blind s)).coins) = 3/2 ∧
    (law fair).avg (variableCost blind lazyQuarter) = 3/4 + (3/2)/128 := by
  norm_num [Law.avg,demand,variableCost,law,fair,World,Fintype.sum_prod_type,blind,
    lazyQuarter,Choice.frequency,Choice.coins,Choice.error,Choice.use,Choice.bits,Choice.out,
    fork,pushBit,flat,value,exactCode,sign,truth,target]

/-- Asymmetry saves a full draw in expectation and still attains
the optimal unpriced blind loss at fair flips. -/
theorem asymmetricBill :
    (law fair).avg (demand blind asymmetric) = 1/4 ∧
    (law fair).avg (fun s => (asymmetric (blind s)).coins) = 1/2 ∧
    (law fair).avg (variableCost blind asymmetric) = 3/4 + (1/2)/128 := by
  norm_num [Law.avg,demand,variableCost,law,fair,World,Fintype.sum_prod_type,blind,
    asymmetric,Choice.frequency,Choice.coins,Choice.error,Choice.use,Choice.bits,Choice.out,
    fork,pushBit,flat,value,exactCode,sign,truth,target]

end Reliability

end Incidence.Transcript.Fair
