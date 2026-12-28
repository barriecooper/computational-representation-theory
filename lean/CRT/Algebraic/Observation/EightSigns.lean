module

public import CRT.Algebraic.Observation.SignedCounts

/-!
# The odd split cannot hide its sign imbalance

For three high readings choose one curvature from two possible values.
Four or more high readings need no curvature.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
open Capped

/-- Intercept radius at fractional location 897/1000. -/
def A : ℝ := 2*(897/1103 : ℝ)^2-1

/-- A common strict lower bound for all competitors with at least three
high readings. The test only needs a curvature budget of 742/1000000. -/
theorem exclude {q : Fin 8 → Query} {D : (Fin 8 → ℂ) → ℂ} {B r : ℝ}
    {k p m w : ℕ} (hs : splits q (17/10) k p m w)
    (total : k+m = 8) (hp : p ≤ k) (hw : w ≤ m) (hk : 3 ≤ k)
    (cap : 742/1000000 ≤ B) (hd : Guarantees q A 4 2 B 8 D r) : 1656068431/1000000000 ≤ r := by
  by_cases h : 4 ≤ k
  · have tot : (k:ℝ)+m = 8 := by exact_mod_cast total
    have kl : (4:ℝ) ≤ k := by exact_mod_cast h
    apply certificate (a := A) (l := -3055193654/1000000000) (b := 0)
      (X := 83659404023/100000000000) (Y := 83659404023/100000000000)
      (Z := 108638394602/100000000000) (W := 108638394602/100000000000) hs
      (by norm_num [A]) (by norm_num) (by norm_num) (by rw [abs_zero]; linarith)
      _ _ (by norm_num) (by linarith) hd
    all_goals apply quadratic <;> norm_num [A]
  have ke : k = 3 := by omega
  have me : m = 5 := by omega
  subst k m
  have pp : (p:ℝ) ≤ 3 := by exact_mod_cast hp
  have ww : (w:ℝ) ≤ 5 := by exact_mod_cast hw
  by_cases t : (2 ≤ p ∧ w ≤ 4) ∨ p = 3 ∨ (p = 1 ∧ w = 0)
  · apply certificate (a := A) (l := -3055193654/1000000000) (b := -742/1000000)
      (X := 83362604023/100000000000) (Y := 83956204023/100000000000)
      (Z := 108701557125/100000000000) (W := 108575288653/100000000000) hs
      (by norm_num [A]) (by norm_num) (by norm_num) (by norm_num; linarith)
      _ _ (by norm_num) _ hd
    · apply quadratic <;> norm_num [A]
    · apply quadratic <;> norm_num [A]
    · push_cast
      rcases t with ⟨a,d⟩ | a | ⟨a,d⟩
      · have i : 2 ≤ (p:ℝ) := by exact_mod_cast a
        have j : (w:ℝ) ≤ 4 := by exact_mod_cast d
        linarith
      · rw [a]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w]
      · norm_num [a,d]

  · have tt : (p ≤ 1 ∧ 1 ≤ w) ∨ p = 0 ∨ (p = 2 ∧ w = 5) := by omega
    apply certificate (a := A) (l := -3055193654/1000000000) (b := 742/1000000)
      (X := 83956204023/100000000000) (Y := 83362604023/100000000000)
      (Z := 108575288653/100000000000) (W := 108701557125/100000000000) hs
      (by norm_num [A]) (by norm_num) (by norm_num) (by norm_num; linarith)
      _ _ (by norm_num) _ hd
    · apply quadratic <;> norm_num [A]
    · apply quadratic <;> norm_num [A]
    · push_cast
      rcases tt with ⟨a,d⟩ | a | ⟨a,d⟩
      · have i : (p:ℝ) ≤ 1 := by exact_mod_cast a
        have j : 1 ≤ (w:ℝ) := by exact_mod_cast d
        linarith
      · rw [a]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w]
      · norm_num [a,d]

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk.Eight
