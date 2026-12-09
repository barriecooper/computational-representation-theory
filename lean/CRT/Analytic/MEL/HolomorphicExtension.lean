module

public import CRT.Analytic.MEL.Circuit
public import CRT.Analytic.Sections.Results.PuncturedLog
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

namespace Incidence

open Set Complex Metric
open scoped Topology

private theorem monomial_log_order_zero_on_ball {r : ℝ} (hr : 0 < r) {n : ℕ}
    {l : ℂ → ℂ} (hl : DifferentiableOn ℂ l (ball 0 r ∩ punctured))
    (he : EqOn (exp ∘ l) (fun z => z ^ n) (ball 0 r ∩ punctured)) : n = 0 := by
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hlt : ρ < r := by dsimp [ρ]; linarith
  have hpath (t : ℝ) : HasDerivAt (l ∘ circleMap 0 ρ) ((n : ℂ) * I) t := by
    have hnorm : ‖circleMap 0 ρ t‖ = ρ := by rw [norm_circleMap_zero, abs_of_pos hρ]
    have hn : circleMap 0 ρ t ≠ 0 := fun h => hρ.ne' (by simpa [h] using hnorm.symm)
    have hm : circleMap 0 ρ t ∈ ball 0 r ∩ punctured :=
      ⟨by simpa [mem_ball, dist_zero_right, hnorm] using hlt, hn⟩
    have ho : IsOpen (ball (0 : ℂ) r ∩ punctured) := isOpen_ball.inter punctured_open
    have hd := log_monomial_deriv ho hm hn
      ((hl _ hm).differentiableAt (ho.mem_nhds hm)) (c := 1)
      (fun z hz => by simpa using he hz)
    have hh := hd.scomp t (hasDerivAt_circleMap 0 ρ t)
    convert hh using 1
    simp only [smul_eq_mul]
    field_simp
  have hperiod : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    simp [circleMap_zero, Complex.exp_mul_I]
  have hi : IntervalIntegrable (fun _ : ℝ => (n : ℂ) * I) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) hi
  rw [intervalIntegral.integral_const] at h
  have hz : ((2 * Real.pi : ℝ) : ℂ) * ((n : ℂ) * I) = 0 := by
    simpa [Function.comp_apply, hperiod, Algebra.smul_def] using h
  by_contra hn
  exact (mul_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne')
    (mul_ne_zero (by exact_mod_cast hn) I_ne_zero)) hz

private theorem log_operand_nonzero_at_zero {G L : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hL : DifferentiableOn ℂ L punctured)
    (he : EqOn (exp ∘ L) G punctured) : G 0 ≠ 0 := by
  have hn : ∀ z ∈ punctured, G z ≠ 0 := fun z hz => he hz ▸ exp_ne_zero (L z)
  have hnz : ¬∀ᶠ z in 𝓝 (0 : ℂ), G z = 0 := by
    intro h
    have h' := h.filter_mono (nhdsWithin_le_nhds (s := punctured) (a := (0 : ℂ)))
    have hz : ∀ᶠ z in 𝓝[punctured] (0 : ℂ), z ∈ punctured := self_mem_nhdsWithin
    obtain ⟨z, hz, hzero⟩ := (hz.and h').exists
    exact hn z hz hzero
  obtain ⟨n, u, hu, hu0, hfac⟩ :=
    (hG.analyticAt 0).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  obtain ⟨U, ho, hU, _, K, hK, hKe⟩ := local_log_section hu0
  have hUe : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ U := hu.continuousAt (ho.mem_nhds hU)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hfac.and (hu.eventually_analyticAt.and hUe))
  have hconst : n = 0 := by
    apply monomial_log_order_zero_on_ball hr (l := fun z => L z - K (u z))
    · intro z hz
      have h := hball hz.1
      exact ((hL z hz.2).mono inter_subset_right).sub (((hK (u z) h.2.2).differentiableAt (ho.mem_nhds h.2.2)).comp z
        h.2.1.differentiableAt).differentiableWithinAt
    · intro z hz
      have h := hball hz.1
      have hf : G z = z ^ n * u z := by simpa [smul_eq_mul] using h.1
      change exp (L z - K (u z)) = z ^ n
      have hLz : exp (L z) = G z := he hz.2
      have hKz : exp (K (u z)) = u z := hKe h.2.2
      rw [exp_sub, hLz, hKz, hf, mul_div_cancel_right₀]
      exact fun hzero => hn z hz.2 (by simp [hf, hzero])
  have h0 := hfac.self_of_nhds
  simpa [hconst, smul_eq_mul, h0] using hu0

private theorem eq_of_eqOn_punctured {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : EqOn f g punctured) : f = g := by
  have hclosed := isClosed_eq hf hg
  have hd : Dense punctured := dense_compl_singleton (0 : ℂ)
  exact funext fun z => hclosed.closure_subset_iff.mpr h (hd z)

/-- Extend the given branch. The small-circle argument removes the possible zero,
and an entire primitive of the logarithmic derivative gives a matching branch. -/
theorem extend_punctured_log {G L : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hL : DifferentiableOn ℂ L punctured)
    (he : EqOn (exp ∘ L) G punctured) :
    ∃ H, Differentiable ℂ H ∧ EqOn H L punctured ∧ exp ∘ H = G := by
  have hn (z : ℂ) : G z ≠ 0 := by
    by_cases hz : z = 0
    · subst z
      exact log_operand_nonzero_at_zero hG hL he
    · exact he hz ▸ exp_ne_zero (L z)
  have hd : Differentiable ℂ (fun z => deriv G z / G z) := hG.deriv.div hG hn
  obtain ⟨T, hT⟩ := hd.isExactOn_univ
  have hTd : Differentiable ℂ T := fun z => (hT z (mem_univ _)).differentiableAt
  let H := fun z => T z + (L 1 - T 1)
  have hH : Differentiable ℂ H := hTd.add_const _
  have hagree : EqOn L H punctured := by
    have hder : EqOn (deriv L) (deriv H) punctured := by
      intro z hz
      have hl := (hL z hz).differentiableAt (punctured_open.mem_nhds hz)
      have hm := log_mul_deriv punctured_open hz hl he (hG z).hasDerivAt
      have hv : deriv L z = deriv G z / G z :=
        (eq_div_iff (hn z)).mpr (by simpa [mul_comm] using hm)
      exact hv.trans ((hT z (mem_univ _)).add_const _).deriv.symm
    exact punctured_open.eqOn_of_deriv_eq puncturedPlane_connected.isPreconnected hL
      hH.differentiableOn hder punctured_one (by simp [H])
  refine ⟨H, hH, hagree.symm, ?_⟩
  apply eq_of_eqOn_punctured (continuous_exp.comp hH.continuous) hG.continuous
  exact fun z hz => (congrArg exp (hagree hz).symm).trans (he hz)

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

/-- Only reachable wires are extended. The rank induction establishes existence
per wire, and uniqueness from agreement on the punctured plane aligns the choices. -/
theorem extend_reachable {f : ℂ → ℂ} (a : D.Assignment punctured f) (hf : Continuous f) :
    ∃ b : D.Assignment univ f, ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) punctured := by
  classical
  have hex (v : V) (hv : D.dag.Reachable v) :
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F (a.value v) punctured := by
    induction hn : (D.dag.rank v).val using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      have argExt {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
          ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ EqOn G (D.arg a.value h i) punctured := by
        have hlt : (D.dag.rank (D.dag.operand v (D.port h i))).val < n := by
          rw [← hn]
          exact D.dag.operand_lt v (D.port h i)
        obtain ⟨F, hFd, hFa⟩ := ih _ hlt _
          (D.operand_reachable hv _) rfl
        exact ⟨fun z => (D.scale v (D.port h i) : ℂ) * F z, hFd.const_mul _,
          fun z hz => congrArg (fun w : ℂ => (D.scale v (D.port h i) : ℂ) * w) (hFa hz)⟩
      cases h : D.dag.node v with
      | input u => exact ⟨id, differentiable_id, fun z hz => ((a.equation v hv z hz).input_eq u h).symm⟩
      | scalar c => exact ⟨fun _ => c, differentiable_const _, fun z hz => ((a.equation v hv z hz).scalar_eq c h).symm⟩
      | gate op k =>
        cases op with
        | mul =>
          obtain ⟨G, hG, hGa⟩ := argExt h 0
          obtain ⟨H, hH, hHa⟩ := argExt h 1
          exact ⟨fun z => G z * H z, hG.mul hH, fun z hz =>
            (congrArg₂ (· * ·) (hGa hz) (hHa hz)).trans ((a.equation v hv z hz).mul_eq k h).symm⟩
        | exp =>
          obtain ⟨G, hG, hGa⟩ := argExt h 0
          exact ⟨exp ∘ G, differentiable_exp.comp hG, fun z hz =>
            (congrArg exp (hGa hz)).trans ((a.equation v hv z hz).exp_eq k h).symm⟩
        | log =>
          obtain ⟨G, hG, hGa⟩ := argExt h 0
          obtain ⟨H, hH, hHa, _⟩ := extend_punctured_log hG (a.holo v hv)
            (fun z hz => ((a.equation v hv z hz).log_eq k h).trans (hGa hz).symm)
          exact ⟨H, hH, hHa⟩
  let F (v : V) := if hv : D.dag.Reachable v then (hex v hv).choose else 0
  have hF (v : V) (hv : D.dag.Reachable v) :
      Differentiable ℂ (F v) ∧ EqOn (F v) (a.value v) punctured := by
    simpa only [F, dite_eq_left hv] using (hex v hv).choose_spec
  refine ⟨⟨F, fun v hv => (hF v hv).1.differentiableOn, ?_, ?_⟩, fun v hv => (hF v hv).2⟩
  · intro v hv z _
    have ha {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        Differentiable ℂ (D.arg F h i) ∧ EqOn (D.arg F h i) (D.arg a.value h i) punctured :=
      let he := hF _ (D.operand_reachable hv (D.port h i))
      ⟨he.1.const_mul _, fun _ hw => congrArg (_ * ·) (he.2 hw)⟩
    have hvf := hF v hv
    constructor
    · intro u h
      exact congrFun (eq_of_eqOn_punctured hvf.1.continuous continuous_id
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).input_eq u h))) z
    · intro c h
      exact congrFun (eq_of_eqOn_punctured hvf.1.continuous continuous_const
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).scalar_eq c h))) z
    · intro k h
      exact congrFun (eq_of_eqOn_punctured hvf.1.continuous ((ha h 0).1.mul (ha h 1).1).continuous
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).mul_eq k h).trans
          (congrArg₂ (· * ·) ((ha h 0).2 hw) ((ha h 1).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_of_eqOn_punctured hvf.1.continuous (continuous_exp.comp (ha h 0).1.continuous)
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).exp_eq k h).trans
          (congrArg exp ((ha h 0).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_of_eqOn_punctured (continuous_exp.comp hvf.1.continuous) (ha h 0).1.continuous
        (fun w hw => (congrArg exp (hvf.2 hw)).trans (((a.equation v hv w hw).log_eq k h).trans
          ((ha h 0).2 hw).symm))) z
  · intro z _
    have hout := hF _ D.output_reachable
    exact congrFun (eq_of_eqOn_punctured (hout.1.const_mul _).continuous hf
      (fun w hw => (congrArg (_ * ·) (hout.2 hw)).trans (a.readout w hw))) z

/-- The polynomial readout is continuous, so it extends with the wire equations. -/
theorem extend_polynomial (p : Polynomial ℂ) (a : D.Assignment punctured (fun z => p.eval z)) :
    ∃ b : D.Assignment univ (fun z => p.eval z),
      ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) punctured := by
  apply D.extend_reachable a
  clear a
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, Pi.add_def] using hp.add hq
  | monomial k c =>
    simpa only [Polynomial.eval_monomial, Pi.pow_apply, id_eq] using
      (continuous_id.pow k).const_mul c

end MELCircuit

#print axioms extend_punctured_log
#print axioms MELCircuit.extend_reachable

end Incidence
