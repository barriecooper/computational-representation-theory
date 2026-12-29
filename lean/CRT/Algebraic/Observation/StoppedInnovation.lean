module

public import CRT.Algebraic.Observation.ConditionalRisk

/-! # Finite predictable transforms and stopped loss

A stream of nested transcripts gives differences orthogonal to all
past tests. A predictable transform therefore adds squared increments
in expectation. For an execution padded after stopping, the same
continuation indicators account for both information and read cost.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Law
open Finset
variable {S T : Type} [Fintype S] {μ : Law S} {f : S → ℝ}

/-- Expected value on the actual finite state space. -/
def avg (μ : Law S) (u : S → ℝ) := ∑ x, μ.mass x * u x

/-- Nested histories of one experiment, with a chosen version of the
conditional mean at each step. All results use only finite prefixes. -/
structure Stream (μ : Law S) (f : S → ℝ) (T : Type) where
  /-- Available history before read k, starting at zero. -/
  obs : ℕ → S → T
  /-- Later histories determine earlier ones. -/
  nested : ∀ k, Determines (obs (k+1)) (obs k)
  /-- Estimate after the prefix. -/
  M : ℕ → S → ℝ
  /-- Normal equations on every prefix. -/
  post : ∀ k, μ.Projection (obs k) f (M k)

namespace Stream
variable (p : Stream μ f T)

/-- Posterior increment on the next answer. -/
def diff (k : ℕ) := p.M (k+1) - p.M k

/-- Finite martingale property in test form. -/
theorem martingale (k : ℕ) (v : S → ℝ) (h : Determines (p.obs k) v) :
    μ.pairing (p.diff k) v = 0 :=
  (innovation (p.nested k) (p.post k) (p.post (k+1))).2.1 v h

/-- The stake is fixed before the corresponding answer. -/
def Predictable (H : ℕ → S → ℝ) := ∀ k, Determines (p.obs k) (H k)

/-- Discrete stochastic integral through the first d steps. -/
def integral (H : ℕ → S → ℝ) (d : ℕ) (x : S) :=
  ∑ k ∈ range d, H k x * p.diff k x

private theorem adapted {H : ℕ → S → ℝ} (h : p.Predictable H) (d : ℕ) :
    Determines (p.obs d) (p.integral H d) := by
  induction d with
  | zero => intro x y _; simp [integral]
  | succ d ih =>
    intro x y e
    have old := p.nested d x y e
    have seen (i : ℕ) : Determines (p.obs i) (p.M i) := (p.post i).seen
    unfold integral
    rw [sum_range_succ,sum_range_succ]
    exact congrArg₂ (· + ·) (ih x y old) (by
      simp only [diff,Pi.sub_apply,h d x y old,seen _ x y e,seen _ x y old])

/-- Expected square of the integral equals expected weighted realized
quadratic variation. Cross terms vanish against past stakes. -/
theorem isometry {H : ℕ → S → ℝ} (h : p.Predictable H) (d : ℕ) :
    μ.avg (fun x => (p.integral H d x)^2) =
    μ.avg (fun x => ∑ k ∈ range d, (H k x)^2 * (p.diff k x)^2) := by
  induction d with
  | zero => simp [avg,integral]
  | succ d ih =>
    have z := p.martingale d (fun x => p.integral H d x * H d x)
      (fun x y e => congrArg₂ (· * ·) (p.adapted h d x y e) (h d x y e))
    calc
      _ = μ.avg (fun x => (p.integral H d x)^2) +
          2 * μ.pairing (p.diff d) (fun x => p.integral H d x * H d x) +
          μ.avg (fun x => (H d x)^2 * (p.diff d x)^2) := by
        simp only [avg,pairing,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [show p.integral H (d+1) x = p.integral H d x + H d x * p.diff d x
          from sum_range_succ _ _]
        ring
      _ = _ := by
        rw [ih]
        simp only [z,mul_zero,add_zero,avg,sum_range_succ,mul_add,sum_add_distrib]

/-- The predictable bracket uses a conditional second moment on the
old cell. It gives the same expectation against every predictable
squared stake, even when the realized square varies within that cell. -/
theorem conditionalVariation {H : ℕ → S → ℝ} (h : p.Predictable H) (d : ℕ) :
    μ.avg (fun x => (p.integral H d x)^2) =
    μ.avg (fun x => ∑ k ∈ range d, (H k x)^2 *
      μ.mean (p.obs k) (fun y => (p.diff k y)^2) x) := by
  rw [p.isometry h]
  simp only [avg,mul_sum]
  rw [sum_comm,sum_comm (s := univ)]
  apply sum_congr rfl
  intro k _
  have z := (μ.project (p.obs k) (fun y => (p.diff k y)^2)).normal
    (fun x => (H k x)^2) (fun x y e => congrArg (· ^ 2) (h k x y e))
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib,← z]
  apply sum_congr rfl
  intro x _
  simp only [Pi.sub_apply]
  ring

/-- Unit stake precisely while the next answer will be requested. -/
def live (τ : S → ℕ) (k : ℕ) (x : S) : ℝ := if k < τ x then 1 else 0

/-- Summing expected continuation indicators counts actual reads,
including repeated addresses. -/
theorem duration (μ : Law S) (τ : S → ℕ) (d : ℕ) (bound : ∀ x, τ x ≤ d) :
    μ.avg (fun x => (τ x : ℝ)) = ∑ k ∈ range d, μ.avg (live τ k) := by
  unfold avg
  rw [sum_comm (s := range d)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  unfold live
  rw [← sum_filter]
  have e : (range d).filter (fun k => k < τ x) = range (τ x) := by
    ext k
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun l => l.trans_le (bound x))
  simp [e]

/-- On a padded execution the attainable loss equals initial risk
minus expected stopped variation plus terminal representation error. -/
theorem stopped {τ : S → ℕ} (pre : p.Predictable (live τ))
    (pad : ∀ k x, τ x ≤ k → p.M (k+1) x = p.M k x)
    (d : ℕ) {g : S → ℝ} (ok : Determines (p.obs d) g) :
    μ.risk f g + μ.avg (fun x => ∑ k ∈ range d, (live τ k x)^2 * (p.diff k x)^2) =
    μ.risk f (p.M 0) + μ.risk (p.M d) g := by
  have tel (j : ℕ) (x : S) : p.integral (live τ) j x = p.M j x - p.M 0 x := by
    induction j with
    | zero => simp [integral]
    | succ j ih =>
      unfold integral at *
      rw [sum_range_succ,ih]
      simp only [diff,Pi.sub_apply,live]
      split
      · ring
      · next e => rw [pad j x (by omega)]; ring
  have first (k : ℕ) : Determines (p.obs k) (p.M 0) := by
    induction k with
    | zero => exact (p.post 0).seen
    | succ k ih => exact fun x y e => ih x y (p.nested k x y e)
  rw [← p.isometry pre,(p.post d).split ok,(p.post d).split (first d)]
  simp only [avg,tel,risk]
  ring

end Stream
end Incidence.Transcript.Law
