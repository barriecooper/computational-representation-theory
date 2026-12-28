module

public import CRT.Algebraic.Observation.SlotSchedule

/-!
# Opposite hypotheses in a quadratic channel

An effective step x includes the known channel phase. Write the squared
joint noise radius as n r². The data depend on one shared coefficient κ.
-/

@[expose] public section
noncomputable section
namespace Incidence.Phase
open Filter Topology
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

/-- One multiplication for the square and a shared weighted readout. -/
def gate (x c κ : ℂ) := x*c + κ*(x*c)^2

/-- A guarantee on the actual tied family with arbitrary decoding. -/
def Safe (x : I → ℂ) (S K r : ℝ) (D : (I → ℂ) → ℂ) (R : ℝ) :=
  ∀ c κ : ℂ, ‖c‖ ≤ S → ‖κ‖ ≤ K → ∀ z : I → ℂ,
    ∑ i, ‖z i‖^2 ≤ Fintype.card I * r^2 →
    ‖D (fun i => gate (x i) c κ + z i) - c‖ ≤ R

/-- Energy per squared velocity when κ times the velocity equals d. -/
def energy (x : I → ℂ) (d : ℂ) : ℝ := ∑ i, ‖x i * (1 + x i*d)‖^2

variable {x : I → ℂ} {S K r R : ℝ} {D : (I → ℂ) → ℂ}

/-- Realize opposite data with opposite shared parameters. -/
theorem hidden (hd : Safe x S K r D R) {s : ℝ} (sp : 0 < s) (hs : s ≤ S)
    {d : ℂ} (hk : ‖d‖ ≤ K*s)
    (he : energy x d * s^2 ≤ Fintype.card I * r^2) : s ≤ R := by
  let κ := d/(s:ℂ)
  have nz : (s:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
  have k : ‖κ‖ ≤ K := by
    rw [show κ = d/(s:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    exact (div_le_iff₀ sp).mpr hk
  have a : ‖(s:ℂ)‖ ≤ S := by simpa [Complex.norm_real,abs_of_pos sp]
  let z (i : I) := gate (x i) s κ
  have hz : ∑ i, ‖z i‖^2 ≤ Fintype.card I * r^2 := by
    apply le_trans _ he
    unfold energy
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [show z i = x i*(1+x i*d)*(s:ℂ) by unfold z gate κ; field_simp,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have p := hd s κ a k (fun i => -z i) (by simpa)
  have m := hd (-s) (-κ) (by simpa using a) (by simpa) z hz
  have eq (i : I) : gate (x i) (-s) (-κ) = -z i := by unfold z gate; ring
  simp only [eq,neg_add_cancel] at m
  simp only [z,add_neg_cancel] at p
  have t := norm_sub_le (D (fun _ => 0) - -(s:ℂ)) (D (fun _ => 0) - (s:ℂ))
  rw [show D (fun _ => 0) - -(s:ℂ) - (D (fun _ => 0) - (s:ℂ)) = 2*(s:ℂ) by ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,show ‖(2:ℂ)‖ = 2 by simp] at t
  linarith

/-- Any strict energy saving persists at a larger velocity. -/
theorem slack (hd : Safe x S K r D R) (hr : 0 < r) (hs : r < S) (hk : 0 ≤ K)
    {d : ℂ} (cap : ‖d‖ ≤ K*r) (he : energy x d < Fintype.card I) : r < R := by
  have t : ∀ᶠ s in 𝓝 r, energy x d * s^2 < Fintype.card I * r^2 :=
    (show ContinuousAt (fun s : ℝ => energy x d * s^2) r by fun_prop).eventually_lt
      continuousAt_const (mul_lt_mul_of_pos_right he (by positivity))
  obtain ⟨s,⟨a,b⟩,c⟩ := ((t.and (eventually_lt_nhds hs)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi r)) |>.and
      (show ∀ᶠ s in 𝓝[>] r, r < s from self_mem_nhdsWithin)).exists
  exact c.trans_le (hidden hd (hr.trans c) b.le
    (cap.trans (mul_le_mul_of_nonneg_left c.le hk)) a.le)

/-- No list of bounded steps beats the floor. -/
theorem floorBound (hd : Safe x S K r D R) (hr : 0 < r) (hs : r ≤ S) (hk : 0 ≤ K)
    (step : ∀ i, ‖x i‖ ≤ 1) : r ≤ R := by
  apply hidden hd hr hs (d := 0) (by rw [norm_zero]; positivity)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa [energy] using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (step i) 2))

open ProductWitnessTangent.Experiment.Schedule

/-- Independent discs for c and the coefficient of x². The tied family
fits by choosing radii S and K S² in slots two and three. -/
def relaxed (x : I → ℂ) (d : Fin 5 → ℝ) (δ : ℝ) : Input I →ₗ[ℂ] (I → ℂ) where
  toFun z i := x i * (d 2 * z.1 2) + x i ^ 2 * (d 3 * z.1 3) + δ * z.2 i
  map_add' a b := by funext i; simp; ring
  map_smul' a b := by funext i; simp; ring

/-- Exact radius for the independent relaxation only. -/
theorem relaxedPrice (x : I → ℂ) (d : Fin 5 → ℝ) (δ : ℝ) :
    IsLeast {R | ∃ D : (I → ℂ) → ℂ, ∀ z : Input I, ‖z‖ ≤ 1 →
      ‖D (relaxed x d δ z) - (d 2 : ℂ) * z.1 2‖ ≤ R}
      ‖BallRecovery.invisible (relaxed x d δ) (slope d)‖ :=
  BallRecovery.minimax (relaxed x d δ) (slope d)

end Incidence.Phase
