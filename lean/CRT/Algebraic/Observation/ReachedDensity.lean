module

public import CRT.Algebraic.Observation.MixedStopping

/-!
# Changing the law at a stopped history

The new density on an attained record is the old conditional mean
of the physical density. `Density.tapes` handles shared fair draws.
`Density.oscillation` needs no common lower bound on record masses.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Law
open Finset
open scoped Classical

variable {S T U : Type} [Fintype S]

/-- A likelihood ratio between strictly positive finite laws. -/
def Density (μ ν : Law S) (L : S → ℝ) := ∀ s, ν.mass s = μ.mass s * L s

/-- Reached mass, indexed by an actual state to exclude null cells. -/
def cell (μ : Law S) (o : S → T) (s : S) := ∑ t with o t = o s, μ.mass t

/-- Every indexed cell contains at least its representative. -/
theorem liveCell (μ : Law S) (o : S → T) (s : S) : 0 < μ.cell o s :=
  sum_pos (fun t _ => μ.pos t) ⟨s,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

namespace Density

variable {μ ν : Law S} {L : S → ℝ} (law : Density μ ν L)
include law

/-- The independent tape law cancels pointwise before any stopping. -/
theorem tapes (d : ℕ) :
    Density (Fair.joint μ d) (Fair.joint ν d) (fun w => L w.2) := by
  intro w
  simp only [Fair.joint,law w.2]
  ring

/-- The stopped likelihood ratio. Use the actual mixed log or any
attained prefix as o, including the outcome of a fresh draw. -/
theorem reached (o : S → T) (s : S) :
    ν.cell o s = μ.cell o s * μ.mean o L s := by
  change _ = μ.cell o s * ((∑ t with o t = o s, μ.mass t * L t) / μ.cell o s)
  rw [mul_div_cancel₀ _ (μ.liveCell o s).ne']
  exact sum_congr rfl fun t _ => law t

/-- Bayes' rule normalized at the random history. -/
theorem reweight (o : S → T) (f : S → ℝ) (s : S) :
    ν.mean o f s = μ.mean o (fun t => L t*f t) s / μ.mean o L s := by
  change (∑ t with o t = o s, ν.mass t * f t) / ν.cell o s =
    ((∑ t with o t = o s, μ.mass t * (L t*f t)) / μ.cell o s) / μ.mean o L s
  rw [law.reached,div_div]
  unfold Density at law
  simp only [law,mul_assoc]

/-- Posterior stability from relative likelihood variation inside a single
cell. Neither depth nor reciprocal cell mass occurs in the conclusion. -/
theorem oscillation (o : S → T) (f : S → ℝ) (s : S) (δ M : ℝ)
    (spread : ∀ t, o t = o s → |L t - μ.mean o L s| ≤ δ * μ.mean o L s)
    (bound : ∀ t, o t = o s → |f t| ≤ M) :
    |ν.mean o f s - μ.mean o f s| ≤ δ * M := by
  let C := univ.filter fun t => o t = o s
  let z := μ.mean o L s
  have scale : ν.cell o s = μ.cell o s * z := law.reached o s
  have h : (ν.mean o f s - μ.mean o f s) * ν.cell o s =
      ∑ t ∈ C, μ.mass t * ((L t-z)*f t) := by
    rw [sub_mul]
    change ((∑ t ∈ C, ν.mass t * f t) / ν.cell o s) * ν.cell o s -
      ((∑ t ∈ C, μ.mass t * f t) / μ.cell o s) * ν.cell o s = _
    rw [div_mul_cancel₀ _ (ν.liveCell o s).ne',scale,← mul_assoc,
      div_mul_cancel₀ _ (μ.liveCell o s).ne',sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rw [law t]
    ring
  apply le_of_mul_le_mul_right _ (ν.liveCell o s)
  calc
    _ = |∑ t ∈ C, μ.mass t * ((L t-z)*f t)| := by rw [← h,abs_mul,abs_of_pos (ν.liveCell o s)]
    _ ≤ ∑ t ∈ C, |μ.mass t * ((L t-z)*f t)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ t ∈ C, μ.mass t * (δ*z*M) := by
      apply sum_le_sum
      intro t ht
      have e := (mem_filter.mp ht).2
      rw [abs_mul,abs_of_pos (μ.pos t),abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (spread t e) (bound t e) (abs_nonneg _)
        ((abs_nonneg _).trans (spread t e))) (μ.pos t).le
    _ = _ := by
      rw [← sum_mul,scale]
      change μ.cell o s * _ = _
      ring

end Density

end Incidence.Transcript.Law
