module

public import Incidence.MELMaximalExtensions

@[expose] public section

namespace Incidence.MELAnnulusControl

open Complex Set

noncomputable def shift : ℂ := 2 * (Real.pi : ℂ) * I

private theorem shift_ne : shift ≠ 0 := by
  unfold shift
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

noncomputable def annulus : Set ℂ := {z | ‖shift‖ / 4 < ‖z‖ ∧ ‖z‖ < ‖shift‖ / 2}

theorem annulus_open : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_contains_circle (t : ℝ) : circleMap 0 (‖shift‖ / 3) t ∈ annulus := by
  have hs : 0 < ‖shift‖ := norm_pos_iff.mpr shift_ne
  change ‖shift‖ / 4 < ‖circleMap 0 (‖shift‖ / 3) t‖ ∧
    ‖circleMap 0 (‖shift‖ / 3) t‖ < ‖shift‖ / 2
  rw [norm_circleMap_zero, abs_of_pos (by positivity)]
  constructor <;> linarith

theorem annulus_no_coordinate_log : ¬ HasLogSection annulus :=
  no_log_section_of_circle annulus_open (div_pos (norm_pos_iff.mpr shift_ne) (by norm_num))
    annulus_contains_circle

noncomputable def shiftedLog (z : ℂ) : ℂ := log (-shift) + log (1 - z / shift)

private theorem inner_slit {z : ℂ} (hz : z ∈ annulus) : 1 - z / shift ∈ slitPlane := by
  have hn : ‖z / shift‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr shift_ne)]
    exact hz.2.trans (by linarith [norm_pos_iff.mpr shift_ne])
  exact mem_slitPlane_of_norm_lt_one (by simpa only [norm_neg] using hn :
    ‖-(z / shift)‖ < 1)

theorem shiftedLog_holomorphic : DifferentiableOn ℂ shiftedLog annulus := by
  intro z hz
  have ha : AnalyticAt ℂ (fun z : ℂ => 1 - z / shift) z :=
    analyticAt_const.sub (analyticAt_id.div_const (c := shift))
  exact (analyticAt_const.add (ha.clog (inner_slit hz))).differentiableAt.differentiableWithinAt

theorem shiftedLog_equation {z : ℂ} (hz : z ∈ annulus) : exp (shiftedLog z) = z - shift := by
  rw [shiftedLog, exp_add, exp_log (neg_ne_zero.mpr shift_ne),
    exp_log (slitPlane_ne_zero (inner_slit hz))]
  rw [mul_sub, mul_one, div_eq_mul_inv]
  have hc : -shift * (z * shift⁻¹) = -z := by
    calc
      _ = -(shift * shift⁻¹) * z := by ring
      _ = _ := by simp [shift_ne]
  rw [hc]
  ring

noncomputable def circuit : MELCircuit (Fin 4) :=
  MELCircuit.chain ![.exp, .log, .log] ![1, 1, 1]

/-- All three gates belong to the actual chain, with the period shift on
the middle wire and its logarithm on the output wire. -/
noncomputable def assignment : circuit.Assignment annulus shiftedLog := by
  let a : Fin 4 → ℂ → ℂ := ![id, exp, fun z => z - shift, shiftedLog]
  unfold circuit
  apply MELCircuit.chain_assignment _ _ a
  · intro v
    fin_cases v
    · exact differentiableOn_id
    · exact differentiable_exp.differentiableOn
    · exact differentiableOn_id.sub (differentiableOn_const _)
    · exact shiftedLog_holomorphic
  · exact fun _ _ => rfl
  · intro i z hz
    fin_cases i
    · change exp z = exp (1 * z)
      rw [one_mul]
    · change exp (z - shift) = 1 * exp z
      rw [one_mul, exp_sub, show exp shift = 1 from exp_two_pi_mul_I, div_one]
    · change exp (shiftedLog z) = 1 * (z - shift)
      rw [one_mul, shiftedLog_equation hz]
  · exact fun _ _ => rfl

theorem assignment_last : assignment.value circuit.output = shiftedLog := rfl

/-- The actual output log on the annulus has no entire extension agreeing there. -/
theorem assignment_no_entire_extension :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ EqOn f (assignment.value circuit.output) annulus := by
  rintro ⟨f, hf, he⟩
  rw [assignment_last] at he
  have hx := annulus_contains_circle 0
  have h : EqOn (exp ∘ f) (fun z => z - shift) annulus :=
    fun z hz => (congrArg exp (he hz)).trans (shiftedLog_equation hz)
  have hall := (show AnalyticOnNhd ℂ (exp ∘ f) univ from
      fun z _ => (differentiable_exp.comp hf).analyticAt z).eq_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun z : ℂ => z - shift) univ from
      fun _ _ => analyticAt_id.sub analyticAt_const)
    (Filter.mem_of_superset (annulus_open.mem_nhds hx) h)
  have hzero : exp (f shift) = 0 := by simpa using congrFun hall shift
  exact exp_ne_zero _ hzero

#print axioms assignment_no_entire_extension

end Incidence.MELAnnulusControl
