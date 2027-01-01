module

public import CRT.Execution.Atlases.ErrorPropagation

/-!
# Advancing in a different state space

Compare an observed reference orbit with an implemented trajectory using
the same envelopes as the dispatch calculus. The next space need not
store a lift of the reference. Supply a gain, a projection defect and an
implementation allowance for each step. Use gain one for pure transfers.
-/

@[expose] public section
noncomputable section
namespace Incidence.FutureState

open AtlasDispatch.ErrorPropagation

/-- One leg of the comparison. The first error is the commutator on
the reference input. The second includes arithmetic or transfer errors. -/
theorem leg {X Y Z : Type} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (A : X → X) (R : X → Y) (S : X → Z) (B : Y → Z) (x : X) (y : Y) (z : Z)
    (g d t : NNReal) (lip : ∀ u v, dist (B u) (B v) ≤ (g : ℝ) * dist u v)
    (defect : dist (S (A x)) (B (R x)) ≤ d) (err : dist (B y) z ≤ t) :
    dist (S (A x)) z ≤ (Envelope.mk g (d+t)).apply (dist (R x) y) := by
  simp only [Envelope.apply, NNReal.coe_add]
  linarith [dist_triangle (S (A x)) (B (R x)) z, dist_triangle (B (R x)) (B y) z,
    lip (R x) y]

/-- Repeated comparison with arbitrary initial error and a separate
allowance per update. The accumulated defect weights earlier errors by
all subsequent gains, as in the atlas run theorem. -/
theorem transport {X Y : Type} [PseudoMetricSpace Y]
    (A : X → X) (R : X → Y) (B : Y → Y) (x : X) (y : ℕ → Y)
    (g d t : NNReal) (e : ℝ) (n : ℕ)
    (start : dist (R x) (y 0) ≤ e)
    (lip : ∀ u v, dist (B u) (B v) ≤ (g : ℝ) * dist u v)
    (defect : ∀ j < n, dist (R (A (A^[j] x))) (B (R (A^[j] x))) ≤ d)
    (err : ∀ j < n, dist (B (y j)) (y (j+1)) ≤ t) :
    dist (R (A^[n] x)) (y n) ≤
      (accumulate (List.replicate n (Envelope.mk g (d+t)))).apply e := by
  induction n with
  | zero => simpa [accumulate, Envelope.identity, Envelope.apply] using start
  | succ n ih =>
    have prev := ih (fun j hj => defect j (by omega)) (fun j hj => err j (by omega))
    rw [Function.iterate_succ_apply', List.replicate_succ', accumulate_append,
      accumulate, accumulate, Envelope.then_identity, Envelope.apply_then]
    exact (leg A R R B _ _ _ g d t lip (defect n (by omega))
      (err n (by omega))).trans (Envelope.monotone _ prev)

end Incidence.FutureState
