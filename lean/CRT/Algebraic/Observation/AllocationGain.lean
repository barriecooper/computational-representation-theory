module

public import CRT.Algebraic.Observation.QueryThreshold

/-!
# The two uses of a signal

`matched` separates immediate estimation from reallocating a final
exact query. `conditionalLoss` prices any visible decoder on the
branches where the reader stops. Use `certificate` independently for
each menu. Equal expected query counts need not mean equal coin costs.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript.Law
open Finset
open scoped Classical

variable {S T U : Type} [Fintype S]

/-- Ideal squared loss if the last query answers exactly with probability
a and the unqueried output is m. -/
def loss (μ : Law S) (f m a : S → ℝ) := μ.avg fun s => (1-a s)*(f s-m s)^2

variable {μ : Law S} {o : S → T} {p : S → U} {f m n a b g v : S → ℝ}

/-- A conditional mean preserves the expectation of its argument. -/
theorem Projection.average (h : μ.Projection o a b) : μ.avg a = μ.avg b := by
  have z := h.normal (fun _ => 1) (fun _ _ _ => rfl)
  simpa [pairing,mul_sub,sum_sub_distrib,avg,sub_eq_zero] using z

/-- Conditional averaging preserves rate bounds on each attained cell. -/
theorem averageRate (μ : Law S) (o : S → T) (h : Rate a) : Rate (μ.mean o a) := by
  intro x
  let C := univ.filter fun y => o y = o x
  have z : 0 < ∑ y ∈ C, μ.mass y :=
    sum_pos (fun y _ => μ.pos y) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  change 0 ≤ (∑ y ∈ C, μ.mass y * a y) / _ ∧ _ ≤ 1
  constructor
  · exact div_nonneg (sum_nonneg fun y _ => mul_nonneg (μ.pos y).le (h y).1) z.le
  · apply (div_le_iff₀ z).mpr
    rw [one_mul]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (μ.pos y).le (h y).2

/-- On branches selected before the answer, the conditional mean minimises
squared loss. The identity works for arbitrary visible weights. -/
theorem weighted (post : μ.Projection o f m) (sel : Determines o a)
    (read : Determines o g) :
    μ.loss f g a = μ.loss f m a + μ.loss m g a := by
  have h := post.normal (fun s => (1-a s)*(m s-g s))
    (fun x y e => by dsimp only; rw [sel x y e,show m x = m y from post.seen x y e,read x y e])
  calc
    _ = μ.loss f m a + μ.loss m g a + 2 * μ.pairing (f-m)
        (fun s => (1-a s)*(m s-g s)) := by
      simp only [loss,avg,pairing,Pi.sub_apply,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by rw [h]; ring

/-- Unqueried risk is the weighted residual variance plus decoder error. -/
theorem conditionalLoss (post : μ.Projection o f m)
    (variance : μ.Projection o (fun s => (f s-m s)^2) v)
    (sel : Determines o a) (read : Determines o g) :
    μ.loss f g a = μ.avg (fun s => (1-a s)*v s) + μ.loss m g a := by
  rw [weighted post sel read]
  have h := variance.normal (fun s => 1-a s) (fun x y e => by dsimp only; rw [sel x y e])
  congr 1
  rw [← sub_eq_zero]
  convert h using 1
  simp only [loss,avg,pairing,Pi.sub_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  ring

/-- The exact matched-rate identity. The second summand can have either
sign. Matching concerns the quota, with no assertion about bit depth. -/
theorem matched (refine : Determines p o) (old : μ.Projection o f m)
    (new : μ.Projection p f n) (variance : μ.Projection p (fun s => (f s-n s)^2) v)
    (sel : Determines p a) (matchRate : μ.Projection o a b) :
    μ.avg a = μ.avg b ∧
    μ.loss f m b - μ.loss f n a =
      μ.loss n m b + μ.avg (fun s => (a s-b s)*v s) := by
  have coarse : Determines p b := visible_mono refine matchRate.seen
  have eq (z : S → ℝ) (hz : Determines p z) :
      μ.loss f n z = μ.avg (fun s => (1-z s)*v s) := by
    simpa [loss,avg] using conditionalLoss new variance hz new.seen
  refine ⟨matchRate.average,?_⟩
  rw [weighted new coarse (visible_mono refine old.seen),eq b coarse,eq a sel]
  simp only [loss,avg,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  ring

/-- At a fixed history law no other continuation under this quota can
beat the threshold even with real-valued output. -/
theorem optimum {t : ℝ} (post : μ.Projection o f m)
    (variance : μ.Projection o (fun s => (f s-m s)^2) v)
    (sel : Determines o a) (rule : Ranked v a t)
    (other : Determines o b) (legal : Rate b) (read : Determines o g)
    (cap : t * μ.avg b ≤ t * μ.avg a) :
    μ.loss f m a ≤ μ.loss f g b := by
  have z := certificate (fun s => (μ.pos s).le) rule legal cap
  have d : 0 ≤ μ.loss m g b := sum_nonneg fun s _ =>
    mul_nonneg (μ.pos s).le (mul_nonneg (sub_nonneg.mpr (legal s).2) (sq_nonneg _))
  rw [conditionalLoss post variance sel post.seen,conditionalLoss post variance other read]
  have zero : μ.loss m m a = 0 := by simp [loss,avg]
  rw [zero,add_zero]
  apply le_add_of_le_of_nonneg _ d
  simp only [avg,sub_mul,one_mul,mul_sub,sum_sub_distrib,← mul_assoc]
  exact sub_le_sub_left z _

end Incidence.Transcript.Law
