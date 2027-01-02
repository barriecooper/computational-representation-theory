module

public import CRT.Algebraic.Observation.PriceWitness

/-!
# When to pay for the reliability flag

`buyFlag` separates packages at odds one to three. `optimalFlag`
also compares within the winning package. `buyBlind` uses the
general margin certificate throughout a neighbourhood of fair
flips. All three quantify over arbitrary finite draw depths.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

namespace Reliability

variable {d : ℕ}

/-- A strict win even against the free fractional blind lower bound. -/
theorem buyFlag :
    fits reliable flag direct ∧ ∀ n (P : Bool → Choice Code n), fits reliable blind P →
      score reliable (1/32) flag direct < score reliable 0 blind P := by
  refine ⟨directBill.1.le,fun n P ok => ?_⟩
  unfold score
  rw [directBill.2]
  linarith [blindFloor P ok]

/-- The exceptional variance is one. All other cells have variance
three quarters, so a threshold between them exactly funds the flag. -/
theorem optimalFlag (P : Bool × Bool → Choice Code d) (ok : fits reliable flag P) :
    score reliable (1/32) flag direct ≤ score reliable (1/32) flag P := by
  let μ := law reliable
  let m := fine reliable
  have rank : Law.Ranked (fun s => 1-(m s)^2) (demand flag direct) (7/8) := by
    intro s
    cases h : s.2.1 <;> cases k : s.1 <;>
      norm_num [m,fine,reliable,h,k,sign,demand,flag,direct,Choice.frequency,Choice.use,flat]
  have ideal : μ.loss target m (demand flag direct) = 9/16 := by
    norm_num [μ,Law.loss,Law.avg,law,World,Fintype.sum_prod_type,demand,flag,direct,
      Choice.frequency,Choice.use,flat,target,sign,truth,m,fine,reliable]
  have q : (7/8:ℝ)*μ.avg (demand flag P) ≤ 7/8*μ.avg (demand flag direct) :=
    mul_le_mul_of_nonneg_left (ok.trans directBill.1.ge) (by norm_num)
  have better := Law.optimum (flagPost reliable) (variance (flagPost reliable))
    (Choice.predictable direct flag).2 rank (Choice.predictable P flag).2
    (Choice.predictable P flag).1 (flagPost reliable).seen q
  unfold score
  rw [directBill.2,← ideal]
  exact add_le_add_right (better.trans (bound _ _ P _ (flagPost reliable))) _

/-- A nonzero neighbourhood of fair flips with explicit mass bounds. -/
theorem band (a : Bias) (lo : 99/200 ≤ a.p) (hi : a.p ≤ 101/200) :
    Law.Band (law fair) (law a) (99/100) (101/100) := by
  intro s
  simp only [law,fair]
  split_ifs <;> constructor <;> linarith

/-- Uniform purchase certificate. Feasibility of every sign or flag policy
is invariant by `fixed`. Even the relaxed old quota in Band.margin works. -/
theorem buyBlind (a : Bias) (lo : 99/200 ≤ a.p) (hi : a.p ≤ 101/200) :
    fits a blind asymmetric ∧ ∀ n (P : Bool × Bool → Choice Code n), fits a flag P →
      score a 0 blind asymmetric < score a (1/32) flag P := by
  have ok : fits a blind asymmetric :=
    (fixed a fair (fun t => (asymmetric t.1).frequency)).le.trans asymmetricBill.1.le
  refine ⟨ok,fun n => ?_⟩
  have h := (band a lo hi).margin (variableCost blind asymmetric)
    (fun P : Bool × Bool → Choice Code n => variableCost flag P)
    (demand blind asymmetric) (fun P => demand flag P)
    (3+0) (3+1/32) (1/4) (74/100) (costPos _ _) (fun P => costPos _ P)
    (fun P s => ((Choice.predictable P flag).1 s).1)
    (by norm_num) ok (fun P e => by linarith [flagFloor P])
    (by rw [asymmetricBill.2.2]; norm_num)
  exact h.2

/-- Fair flips themselves are in the blind region. No symmetry premise
on how the competing reader uses the two sign histories. -/
theorem atFair :
    fits fair blind asymmetric ∧ ∀ n (P : Bool × Bool → Choice Code n), fits fair flag P →
      score fair 0 blind asymmetric < score fair (1/32) flag P :=
  buyBlind fair (by norm_num [fair]) (by norm_num [fair])

end Reliability

end Incidence.Transcript.Fair
