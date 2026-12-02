module

public import Incidence.PrincipalEMLScaleData
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Incidence.EMLCircuit

open Complex

noncomputable section

variable {V S : Type} [Fintype V] {C : EMLCircuit V S} {s : S → ℂ} {U : Set ℂ}

/-- Append one shifted addition of the shared log-two wire. -/
def ScaleStage.addLogTwo {t : ℝ} {k : Nat} (d : ScaleStage C s U t k) :
    ScaleStage C s U (t + Real.log 2) (k + 22) := by
  let a := d.constants
  let D := shiftedAddition d.circuit d.logarithm a.logTwo d.two a.zero a.logThree a.one
  let h := additionInclusion d.circuit d.logarithm a.logTwo d.two a.zero a.logThree a.one
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨_, inferInstance, D, _, d.inclusion.trans h, ?_, a.lift h, _,
    h.wire d.two_value, .inr 3, ?_, add_nonneg d.nonneg hl⟩
  · rw [shiftedAddition_stored, d.stored, Nat.add_assoc]
  · have hlog : (↑(Real.log 2) : ℂ) = log 2 := by
      simp
    have hwire : d.circuit.WireValue s U a.logTwo (fun _ => (↑(Real.log 2) : ℂ)) := by
      rw [hlog]
      exact a.logTwo_value
    have hv := shiftedAddition_represents d.circuit s U _ _ _ _ _ _ _ _
      d.log_value hwire d.two_value a.zero_value a.logThree_value a.one_value
      (fun _ _ => ⟨by simpa using (show -2 < t by linarith [d.nonneg]), real_strip t⟩)
      (fun _ _ => real_strip (Real.log 2))
      (fun _ _ => by rw [← ofReal_add]; exact real_strip (t + Real.log 2))
    intro x hx
    have he := hv x hx
    change D.evalAt s (.inr 3) x = _ at he
    simpa [ofReal_add] using he

/-- Exact number of gates added by the binary accumulator, including its seed. -/
def binaryLogCost (n : Nat) : Nat :=
  if n < 2 then 4 + 22 * n
  else binaryLogCost (n / 2) + 22 + 22 * (n % 2)
termination_by n
decreasing_by omega

/-- Read a binary prefix recursively, then double it and append the low bit. -/
def binaryLogStage (a : ScaleInputs C s U) (n : Nat) :
    ScaleStage C s U ((n : ℝ) * Real.log 2) (binaryLogCost n) := by
  rw [binaryLogCost]
  split
  next h =>
    let seed := scaleSeed a a.one (B := 1) le_rfl (by simpa using a.one_value)
    by_cases hz : n = 0
    · subst n
      simpa using seed
    · have ho : n = 1 := by omega
      subst n
      simpa using seed.addLogTwo
  next h =>
    let d := (binaryLogStage a (n / 2)).double
    by_cases hm : n % 2 = 0
    · have hv : (n : ℝ) * Real.log 2 = 2 * ((↑(n / 2) : ℝ) * Real.log 2) := by
        have hc : (n : ℝ) = 2 * (↑(n / 2) : ℝ) := by exact_mod_cast (show n = 2 * (n / 2) by omega)
        rw [hc]
        ring
      simpa only [hm, Nat.mul_zero, Nat.add_zero, hv] using d
    · have hm1 : n % 2 = 1 := by omega
      have hv : (n : ℝ) * Real.log 2 = 2 * ((↑(n / 2) : ℝ) * Real.log 2) + Real.log 2 := by
        have hc : (n : ℝ) = 2 * (↑(n / 2) : ℝ) + 1 := by exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
        rw [hc]
        ring
      simpa only [hm1, Nat.mul_one, hv] using d.addLogTwo
termination_by n
decreasing_by omega

theorem binaryLogCost_le (n : Nat) : binaryLogCost n ≤ 26 + 44 * Nat.log 2 n := by
  rw [binaryLogCost]
  split
  next h => omega
  next h =>
    have ih := binaryLogCost_le (n / 2)
    rw [Nat.log_div_base] at ih
    have hl : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ n by omega))
    omega
termination_by n
decreasing_by omega

theorem binaryLog_value_pos {n : Nat} (hn : 0 < n) :
    0 < (n : ℝ) * Real.log 2 :=
  mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num))

/-- Shared scale and shift data for 2^n. -/
def binaryRestoration (a : ScaleInputs C s U) (n : Nat) :
    ScaleData C s U ((2 : ℝ) ^ n) 1 (1 + (n : ℝ) * Real.log 2) (binaryLogCost n + 8) := by
  have he : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  simpa only [he] using (binaryLogStage a n).restore

example : binaryLogCost 8 = 92 := by norm_num [binaryLogCost]
example : binaryLogCost 9 = 114 := by norm_num [binaryLogCost]

end

end Incidence.EMLCircuit
