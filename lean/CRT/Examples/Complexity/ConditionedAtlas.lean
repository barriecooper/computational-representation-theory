module

public import CRT.Execution.Atlases.Dispatch
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

namespace Incidence.AtlasDispatch.Conditioned

def domain : Set ℚ := {x | 0 ≤ x ∧ x ≤ 2}
def target (x : ℚ) : ℚ := x / (1 + x)
def originalPivot (x : ℚ) : ℚ := x * (1 + x)
def shiftedPivot (x : ℚ) : ℚ := 1 + x

/-- The far chart evaluates the original scalar equation. The near
chart solves the cancelled equation, with a different marked pivot. -/
def far : Chart ℚ ℚ :=
  ⟨fun x => decide (1 ≤ x ∧ x ≤ 2), fun x => (x*x) / originalPivot x, 2, 4, 2, 1⟩

def near : Chart ℚ ℚ :=
  ⟨fun x => decide (0 ≤ x ∧ x ≤ 1), target, 2, 2, 2, 1⟩

def atlas : List (Chart ℚ ℚ) := [far, near]

theorem far_correct {x : ℚ} (hx : 0 < x) : far.eval x = target x := by
  have h : (1 : ℚ) + x ≠ 0 := by positivity
  change (x*x) / (x*(1+x)) = x / (1+x)
  field_simp [hx.ne', h]

theorem shifted_equation {x : ℚ} (hx : x ∈ domain) (s : ℚ) :
    shiftedPivot x * s = x ↔ s = target x := by
  have h : 0 < shiftedPivot x := by
    change 0 < 1 + x
    have hx₀ : 0 ≤ x := hx.1
    positivity
  rw [mul_comm]
  exact (eq_div_iff h.ne').symm

theorem original_equation {x : ℚ} (hx : 0 < x) (s : ℚ) :
    originalPivot x * s = x*x ↔ s = target x := by
  have h : 0 < originalPivot x := by unfold originalPivot; positivity
  rw [mul_comm, ← far_correct hx]
  exact (eq_div_iff h.ne').symm

theorem implements : Implements atlas domain target where
  covers x hx := by
    by_cases h : 1 ≤ x
    · exact ⟨far, by simp [atlas], decide_eq_true ⟨h, hx.2⟩⟩
    · exact ⟨near, by simp [atlas], decide_eq_true ⟨hx.1, le_of_not_ge h⟩⟩
  sound c hc x ht := by
    simp only [atlas, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have h : 1 ≤ x ∧ x ≤ 2 := of_decide_eq_true ht
      exact ⟨by linarith, h.2⟩
    · have h : 0 ≤ x ∧ x ≤ 1 := of_decide_eq_true ht
      exact ⟨h.1, by linarith⟩
  correct c hc x ht := by
    simp only [atlas, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have h : 1 ≤ x ∧ x ≤ 2 := of_decide_eq_true ht
      exact far_correct (by linarith)
    · rfl

theorem selected_inverse_le_one (x : ℚ) :
    (far.test x = true → (originalPivot x)⁻¹ ≤ 1) ∧
    (near.test x = true → (shiftedPivot x)⁻¹ ≤ 1) := by
  constructor <;> intro h
  · have hx : 1 ≤ x ∧ x ≤ 2 := of_decide_eq_true h
    apply inv_le_one_of_one_le₀
    unfold originalPivot
    nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ x by linarith)]
  · have hx : 0 ≤ x ∧ x ≤ 1 := of_decide_eq_true h
    apply inv_le_one_of_one_le₀
    unfold shiftedPivot
    linarith

theorem original_inverse_unbounded (M : ℚ) :
    ∃ x ∈ domain, 0 < x ∧ M < (originalPivot x)⁻¹ := by
  let a := max 1 (M + 1)
  have ha : 1 ≤ a := le_max_left ..
  have haM : M + 1 ≤ a := le_max_right ..
  have hpos : 0 < 2 * a := by linarith
  let x := (2 * a)⁻¹
  have hx : 0 < x := inv_pos.mpr hpos
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨x, ⟨hx.le, hx1.trans (by norm_num)⟩, hx, ?_⟩
  have hbound : originalPivot x ≤ a⁻¹ := by
    calc
      x * (1 + x) ≤ x * 2 := mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ = a⁻¹ := by
        dsimp [x]
        field_simp [show a ≠ 0 by linarith]
  have hp : 0 < originalPivot x := by unfold originalPivot; positivity
  have h : a ≤ (originalPivot x)⁻¹ := by
    simpa using (inv_le_inv₀ (inv_pos.mpr (by linarith : 0 < a)) hp).mpr hbound
  linarith

/-- The overlap, lower boundary and miss include the actual dispatch trace.
Charges count source comparisons and arithmetic operations on rationals. -/
theorem trace_controls :
    dispatch 1 atlas = (some (1/2), [.tested true 2, .evaluated 4]) ∧
    near.test 1 = true ∧ near.eval 1 = far.eval 1 ∧
    dispatch 0 atlas = (some 0, [.tested false 2, .tested true 2, .evaluated 2]) ∧
    dispatch 3 atlas = (none, [.tested false 2, .tested false 2]) := by decide +kernel

theorem source_cost_and_storage (x : ℚ) :
    cost (dispatch x atlas) ≤ 6 ∧ cost (dispatch 1 atlas) = 6 ∧
      (storage 2 0 atlas).tests = 4 ∧ (storage 2 0 atlas).evaluators = 2 ∧
      (storage 2 0 atlas).selector = 2 := by
  exact ⟨(cost_le_worstCharge x atlas).trans (by decide), by decide⟩

/-- The new chart selects one state at the boundary where every state
satisfies the old equation. -/
theorem singular_boundary (s : ℚ) :
    originalPivot 0 * s = 0 ∧ (shiftedPivot 0 * s = 0 ↔ s = 0) := by
  simp [originalPivot, shiftedPivot]

/-- An independent singleton implementation uses the shifted equation
on the entire declared domain. This controls any efficiency inference
from the bounded inverse of the selected charts. -/
def stableOnly : Chart ℚ ℚ :=
  ⟨fun x => decide (0 ≤ x ∧ x ≤ 2), target, 2, 2, 2, 1⟩

theorem stableOnly_implements : Implements [stableOnly] domain target where
  covers x hx := ⟨stableOnly, by simp, decide_eq_true hx⟩
  sound c hc x ht := by
    have h : c = stableOnly := List.mem_singleton.mp hc
    subst c
    exact (of_decide_eq_true ht : 0 ≤ x ∧ x ≤ 2)
  correct c hc _ _ := by
    have h : c = stableOnly := List.mem_singleton.mp hc
    subst c
    rfl

theorem stableOnly_comparison (x : ℚ) :
    (dispatch x atlas).1 = (dispatch x [stableOnly]).1 ∧
      cost (dispatch x [stableOnly]) ≤ 4 ∧
      (dispatcherClass ℚ ℚ).Within domain target 4 :=
  ⟨implements.same_output stableOnly_implements x, cost_le_worstCharge x [stableOnly],
    stableOnly_implements.within⟩

/-- Exact propagation of a rational right-hand-side perturbation through
the new pivot, uniformly including the boundary. -/
theorem shifted_perturbation {x : ℚ} (hx : x ∈ domain) (ε : ℚ) :
    |(x + ε) / shiftedPivot x - target x| ≤ |ε| := by
  have hp : 1 ≤ shiftedPivot x := by
    change 1 ≤ 1 + x
    have hh := hx.1
    linarith
  change |(x + ε) / shiftedPivot x - x / shiftedPivot x| ≤ |ε|
  rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos (by linarith : 0 < shiftedPivot x)]
  exact (div_le_iff₀ (by linarith : 0 < shiftedPivot x)).mpr
    (le_mul_of_one_le_right (abs_nonneg _) hp)

end Incidence.AtlasDispatch.Conditioned
