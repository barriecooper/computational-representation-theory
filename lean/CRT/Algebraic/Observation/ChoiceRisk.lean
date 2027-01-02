module

public import CRT.Algebraic.Observation.LastQuery

/-!
# From adaptive coin trees to the allocation bound

Freeze one tape only for the proof. On each fixed tape the stop
estimate and the decision are functions of the visible history.
Average the weighted projection inequalities back over tapes to get
`floor`, a lower bound on every implementation at its own mean rate.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Fair
open Finset
open scoped Classical

variable {S T A : Type} {d : ℕ} [Fintype S]

/-- Interchange the physical and tape averages without changing the controller. -/
theorem exchange (μ : Law S) (g : S → Tape d → ℝ) :
    μ.avg (fun s => mean (g s)) = mean (fun u => μ.avg (fun s => g s u)) := by
  simp only [Law.avg,mean,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]

/-- Monotonicity on the uniform padded tape. -/
theorem monoMean {g h : Tape d → ℝ} (le : ∀ u, g u ≤ h u) : mean g ≤ mean h :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => le u) (by positivity)

namespace Choice

/-- Physical-state loss including paid and unpaid branches. -/
def error (P : Choice A d) (val : A → ℝ) (b : Bool) (z : ℝ) :=
  mean fun u => (z - val (P.out u b))^2

/-- Expected real draw count on a given history. -/
def coins (P : Choice A d) := mean fun u => (P.bits u : ℝ)

/-- Average of the frozen stop weights. -/
theorem skip (P : Choice A d) (c : ℝ) :
    mean (fun u => (1-P.use u)*c) = (1-P.frequency)*c := by
  simp only [frequency,mean,← sum_mul,sum_sub_distrib,sum_const,card_univ,size,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- A lower bound that still allows the unqueried output itself to depend
on the coin history. No early revelation of the query reply is allowed. -/
theorem floor (μ : Law S) (o : S → T) (P : T → Choice A d)
    (val : A → ℝ) (y : S → Bool) (f m : S → ℝ) (post : μ.Projection o f m) :
    μ.loss f m (fun s => (P (o s)).frequency) ≤
      μ.avg (fun s => (P (o s)).error val (y s) (f s)) := by
  let a (u : Tape d) (s : S) := (P (o s)).use u
  let g (u : Tape d) (s : S) := val ((P (o s)).out u false)
  have eq : μ.loss f m (fun s => (P (o s)).frequency) =
      mean (fun u => μ.loss f m (a u)) := by
    unfold Law.loss a
    rw [← exchange μ (fun s u => (1-(P (o s)).use u)*(f s-m s)^2)]
    simp only [skip]
  rw [eq]
  unfold error
  rw [exchange]
  apply monoMean
  intro u
  have ha : Determines o (a u) := fun s t e => by simp [a,e]
  have hg : Determines o (g u) := fun s t e => by simp [g,e]
  have bounds (s : S) : a u s ≤ 1 := by
    rcases (P (o s)).before u false with ⟨h,_⟩|h <;> simp [a,h]
  have pos : 0 ≤ μ.loss m (g u) (a u) := sum_nonneg fun s _ =>
    mul_nonneg (μ.pos s).le (mul_nonneg (sub_nonneg.mpr (bounds s)) (sq_nonneg _))
  apply le_trans (show μ.loss f m (a u) ≤ μ.loss f (g u) (a u) by
    rw [Law.weighted post ha hg]; exact le_add_of_nonneg_right pos)
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (μ.pos s).le
  rcases (P (o s)).before u (y s) with ⟨h,e⟩|h
  · simp [a,g,h,e]
  · simp only [a,h,sub_self,zero_mul]
    exact sq_nonneg _

/-- Enough credit for every executed bit is needed in addition to the
query allowance. This inequality discards only nonnegative charges. -/
theorem freeBound (μ : Law S) (o : S → T) (P : T → Choice A d)
    (val : A → ℝ) (y : S → Bool) (f m : S → ℝ) (post : μ.Projection o f m)
    (c : ℝ) (hc : 0 ≤ c) :
    μ.loss f m (fun s => (P (o s)).frequency) ≤
      μ.avg (fun s => (P (o s)).error val (y s) (f s) + c*(P (o s)).coins) := by
  apply (floor μ o P val y f m post).trans
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (μ.pos s).le
  apply le_add_of_nonneg_right
  exact mul_nonneg hc (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))

end Choice

end Incidence.Transcript.Fair
