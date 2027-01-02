module

public import CRT.Algebraic.Observation.ReachedDensity

/-!
# Uniform control and purchase margins

Local energy oscillation bounds the conditional change on any record.
For expected expenditures use `Band.compare` instead. `Band.margin`
compares a feasible witness with a whole competing menu, allowing that
some competitors may become affordable under the new law.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Law
open Finset
open scoped Classical

variable {S T U : Type} [Fintype S]

namespace Density

variable {μ ν : Law S} {L : S → ℝ} (law : Density μ ν L)
include law

/-- The minimum atom never enters. Pairwise likelihood bounds on a
cell imply the relative deviation test used in `oscillation`. -/
theorem pairwise (o : S → T) (f : S → ℝ) (s : S) (δ M : ℝ)
    (spread : ∀ t u, o t = o s → o u = o s → |L t-L u| ≤ δ * L u)
    (bound : ∀ t, o t = o s → |f t| ≤ M) :
    |ν.mean o f s - μ.mean o f s| ≤ δ * M := by
  apply law.oscillation o f s δ M _ bound
  intro t ht
  let C := univ.filter fun u => o u = o s
  have eq : μ.mean o L s * μ.cell o s = ∑ u ∈ C, μ.mass u * L u :=
    div_mul_cancel₀ _ (μ.liveCell o s).ne'
  apply le_of_mul_le_mul_right _ (μ.liveCell o s)
  rw [← abs_of_pos (μ.liveCell o s)] -- keep signs explicit
  have e : (L t - μ.mean o L s) * μ.cell o s = ∑ u ∈ C, μ.mass u * (L t-L u) := by
    rw [sub_mul,eq]
    change L t * (∑ u ∈ C, μ.mass u) - _ = _
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    ring
  rw [← abs_mul,e,abs_of_pos (μ.liveCell o s),mul_assoc,eq,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u hu
  rw [abs_mul,abs_of_pos (μ.pos u),mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (spread t u ht (mem_filter.mp hu).2) (μ.pos u).le

/-- If the log tilt changes by at most D within this attained history,
the constant normaliser cancels. This applies to any number of questions. -/
theorem energy (o : S → T) (f : S → ℝ) (s : S) (D M c : ℝ)
    (pc : 0 < c) (E : S → ℝ) (tilt : ∀ t, L t = c * Real.exp (-E t))
    (osc : ∀ t u, o t = o s → o u = o s → E u - E t ≤ D)
    (bound : ∀ t, o t = o s → |f t| ≤ M) :
    |ν.mean o f s - μ.mean o f s| ≤ (Real.exp D - 1) * M := by
  apply law.pairwise o f s _ _ _ bound
  have rel (t u : S) (ht : o t = o s) (hu : o u = o s) :
      L t ≤ Real.exp D * L u := by
    rw [tilt,tilt,mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [osc t u ht hu])) pc.le
  intro t u ht hu
  have nn : 0 ≤ Real.exp D - 1 := sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by linarith [osc u u hu hu]))
  rw [abs_le]
  constructor
  · rcases le_total (L u) (L t) with h|h
    · have p : 0 ≤ L u := by rw [tilt]; positivity
      linarith [mul_nonneg nn p]
    · linarith [rel u t hu ht,mul_le_mul_of_nonneg_left h nn]
  · linarith [rel t u ht hu]

end Density

/-- Relative mass bounds for the fixed state space. -/
def Band (μ ν : Law S) (l u : ℝ) :=
  ∀ s, l * μ.mass s ≤ ν.mass s ∧ ν.mass s ≤ u * μ.mass s

namespace Band

variable {μ ν : Law S} {l u : ℝ} (h : Band μ ν l u)
include h

/-- One rule covers risk of any fixed decoder, expected query and bit
counts, and their nonnegatively priced sum. -/
theorem compare (g : S → ℝ) (nn : ∀ s, 0 ≤ g s) :
    l * μ.avg g ≤ ν.avg g ∧ ν.avg g ≤ u * μ.avg g := by
  simp only [avg,mul_sum,← mul_assoc]
  exact ⟨sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s).1 (nn s),
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s).2 (nn s)⟩

/-- Transfer a strict purchase decision. Supply a witness fitting the
new quota and a lower bound for *all* competitors fitting the relaxed
old quota. Fixed package fees need no likelihood padding. -/
theorem margin {K : Type} (g : S → ℝ) (r : K → S → ℝ) (a : S → ℝ)
    (b : K → S → ℝ) (A B cap floor : ℝ)
    (gn : ∀ s, 0 ≤ g s) (rn : ∀ k s, 0 ≤ r k s) (bn : ∀ k s, 0 ≤ b k s)
    (pos : 0 ≤ l) (fits : ν.avg a ≤ cap)
    (all : ∀ k, l * μ.avg (b k) ≤ cap → floor ≤ μ.avg (r k))
    (gap : A + u * μ.avg g < B + l * floor) :
    ν.avg a ≤ cap ∧ ∀ k, ν.avg (b k) ≤ cap → A + ν.avg g < B + ν.avg (r k) := by
  refine ⟨fits,fun k ok => ?_⟩
  have old := all k ((h.compare _ (bn k)).1.trans ok)
  linarith only [(h.compare g gn).2,gap,(h.compare _ (rn k)).1,
    mul_le_mul_of_nonneg_left old pos]

end Band

end Incidence.Transcript.Law
