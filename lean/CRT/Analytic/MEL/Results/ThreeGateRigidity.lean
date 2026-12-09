module

public import CRT.Analytic.MEL.MaximalDomains
public import CRT.Analytic.MEL.ArithmeticExtraction
public import CRT.Analytic.MEL.PowerCost

@[expose] public section

namespace Incidence

open Set Complex Polynomial
open scoped ENat

/-- A holomorphic log of a nonzero power gives a coordinate log after fixing
the scalar ambiguity at a base point. -/
theorem hasLogSection_of_monomial_log {U : Set ℂ} (ho : IsOpen U)
    (hc : IsConnected U) (hU : U ⊆ punctured) {l : ℂ → ℂ} {c : ℂ} {k : ℕ}
    (hk : k ≠ 0) (hl : DifferentiableOn ℂ l U)
    (he : EqOn (exp ∘ l) (fun z => c * z ^ k) U) : HasLogSection U := by
  let H : ℂ → ℂ := fun z => l z / (k : ℂ)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hdH : DifferentiableOn ℂ H U := hl.div_const _
  have hderH {z : ℂ} (hz : z ∈ U) : HasDerivAt H (1 / z) z := by
    have hlz := (hl z hz).differentiableAt (ho.mem_nhds hz)
    have hd := (log_monomial_deriv ho hz (hU hz) hlz he).div_const (k : ℂ)
    convert hd using 1
    field_simp [show z ≠ 0 from hU hz, hk']
  let Q : ℂ → ℂ := fun z => exp (H z) / z
  have hderQ {z : ℂ} (hz : z ∈ U) : HasDerivAt Q 0 z := by
    have hh := (Complex.hasDerivAt_exp (H z)).comp z (hderH hz)
    convert hh.div (hasDerivAt_id z) (hU hz) using 1
    · rfl
    · change 0 = (exp (H z) * (1 / z) * z - exp (H z) * 1) / z ^ 2
      field_simp [show z ≠ 0 from hU hz]; ring
  obtain ⟨x, hx⟩ := hc.nonempty
  have hdQ : DifferentiableOn ℂ Q U := fun _ hz => (hderQ hz).differentiableAt.differentiableWithinAt
  have hconst : EqOn Q (fun _ => Q x) U := ho.eqOn_of_deriv_eq hc.isPreconnected hdQ
    (differentiableOn_const _) (fun _ hz => by simp [(hderQ hz).deriv]) hx rfl
  have hq : Q x ≠ 0 := div_ne_zero (exp_ne_zero _) (hU hx)
  refine ⟨fun z => H z - log (Q x), hdH.sub (differentiableOn_const _), fun z hz => ?_⟩
  have heq : exp (H z) = z * Q x := by
    have hp : exp (H z) / z = Q x := hconst hz
    exact ((div_eq_iff (show z ≠ 0 from hU hz)).mp hp).trans (mul_comm _ _)
  change exp (H z - log (Q x)) = z
  rw [exp_sub, exp_log hq, heq, mul_div_cancel_right₀ _ hq]

private theorem affine_log_of_exp_monomial {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U) {l : ℂ → ℂ} {c d : ℂ} {k : ℕ}
    (hl : DifferentiableOn ℂ l U)
    (he : EqOn (exp ∘ l) (fun z => c * z ^ k * exp (d * z)) U) :
    ∃ b : ℂ, EqOn (fun z => d * z + b) l U := by
  let g : ℂ → ℂ := fun z => l z - d * z
  have hg : DifferentiableOn ℂ g U := hl.sub (differentiableOn_id.const_mul d)
  have he' : EqOn (exp ∘ g) (fun z => c * z ^ k) U := by
    intro z hz
    change exp (l z - d * z) = c * z ^ k
    rw [exp_sub, show exp (l z) = _ from he hz, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have hk : k = 0 := by
    by_contra hn
    exact hlog (hasLogSection_of_monomial_log ho hc hU hn hg he')
  obtain ⟨x, hx⟩ := hc.nonempty
  have hder {z : ℂ} (hz : z ∈ U) : deriv g z = 0 := by
    simpa [hk] using
      (log_monomial_deriv ho hz (hU hz) ((hg z hz).differentiableAt (ho.mem_nhds hz)) he').deriv
  have hconst : EqOn g (fun _ => g x) U := ho.eqOn_of_deriv_eq hc.isPreconnected hg
    (differentiableOn_const _) (fun _ hz => by simp [hder hz]) hx rfl
  refine ⟨g x, fun z hz => ?_⟩
  have hh : l z - d * z = g x := hconst hz
  linear_combination -hh

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)

private theorem layer_lt_output_of_reachable {v : V} (hv : D.dag.Reachable v)
    (hne : v ≠ D.output) : D.layer v < D.layer D.output := by
  obtain ⟨p⟩ := hv
  induction p with
  | root j =>
    exfalso
    apply hne
    have hj : j.val = ⟨0, by simp [D.singleOutput]⟩ := by
      apply Fin.ext
      have hlt := j.val.isLt
      have hs := D.singleOutput
      omega
    exact j.property.symm.trans (congrArg D.dag.output hj)
  | @step w v p port ih =>
    have hs : D.layer v < D.layer w := by
      obtain ⟨i, hi⟩ := port
      cases h : D.dag.node w with
      | input u =>
        have he : (D.dag.node w).arity = 0 := by rw [h]; rfl
        exact (Fin.cast he i).elim0
      | scalar c =>
        have he : (D.dag.node w).arity = 0 := by rw [h]; rfl
        exact (Fin.cast he i).elim0
      | gate op k => simpa only [hi] using D.operand_layer_lt h i
    by_cases hw : w = D.output
    · simpa [hw] using hs
    · exact hs.trans (ih hw)

private theorem second_layer_extends {U : Set ℂ} {f : ℂ → ℂ} (a : D.Assignment U f)
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    {v : V} (hv : D.dag.Reachable v) (hb : D.layer v ≤ 2) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F (a.value v) U := by
  cases h : D.dag.node v with
  | input i => exact ⟨id, differentiable_id, fun z hz => ((a.equation v hv z hz).input_eq i h).symm⟩
  | scalar c => exact ⟨fun _ => c, differentiable_const _,
      fun z hz => ((a.equation v hv z hz).scalar_eq c h).symm⟩
  | gate op n =>
    have ha (i : Fin op.arity) := D.first_arg_without_log a ho hc hU hlog hv h hb i
    cases op with
    | mul =>
      obtain ⟨c, d, k, _, h₁⟩ := ha 0
      obtain ⟨b, e, j, _, h₂⟩ := ha 1
      refine ⟨fun z => (c * z ^ k * exp (d * z)) * (b * z ^ j * exp (e * z)), by fun_prop, ?_⟩
      intro z hz
      exact (congrArg₂ (· * ·) (h₁ hz).symm (h₂ hz).symm).trans
        ((a.equation v hv z hz).mul_eq n h).symm
    | exp =>
      obtain ⟨c, d, k, _, he⟩ := ha 0
      exact ⟨fun z => exp (c * z ^ k * exp (d * z)), by fun_prop, fun z hz =>
        (congrArg exp (he hz).symm).trans ((a.equation v hv z hz).exp_eq n h).symm⟩
    | log =>
      obtain ⟨c, d, k, _, he⟩ := ha 0
      obtain ⟨b, hL⟩ := affine_log_of_exp_monomial ho hc hU hlog (a.holo v hv)
        (fun z hz => ((a.equation v hv z hz).log_eq n h).trans (he hz))
      exact ⟨fun z => d * z + b, by fun_prop, hL⟩

private theorem eval_entire (p : Polynomial ℂ) : Differentiable ℂ (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add, Pi.add_def] using hp.add hq
  | monomial k c =>
    simpa only [eval_monomial, Pi.pow_apply, id_eq] using (differentiable_id.pow k).const_mul c

/-- Entire extensions of the actual reachable wires determine an entire
assignment, by the identity theorem on the original nonempty open. -/
theorem entire_assignment_of_extensions {U : Set ℂ} {f : ℂ → ℂ}
    (a : D.Assignment U f) (ho : IsOpen U) (hn : U.Nonempty) (hf : Differentiable ℂ f)
    (hex : ∀ v, D.dag.Reachable v → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F (a.value v) U) :
    ∃ b : D.Assignment univ f, ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) U := by
  classical
  have eq_of_entire {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
      (he : EqOn g h U) : g = h := by
    obtain ⟨x, hx⟩ := hn
    have hg' : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
    have hh' : AnalyticOnNhd ℂ h univ := fun z _ => hh.analyticAt z
    exact hg'.eq_of_eventuallyEq hh' (Filter.mem_of_superset (ho.mem_nhds hx) he)
  let F (v : V) := if hv : D.dag.Reachable v then (hex v hv).choose else 0
  have hF (v : V) (hv : D.dag.Reachable v) :
      Differentiable ℂ (F v) ∧ EqOn (F v) (a.value v) U := by
    simpa only [F, dite_eq_left hv] using (hex v hv).choose_spec
  refine ⟨⟨F, fun v hv => (hF v hv).1.differentiableOn, ?_, ?_⟩, fun v hv => (hF v hv).2⟩
  · intro v hv z _
    have ha {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        Differentiable ℂ (D.arg F h i) ∧ EqOn (D.arg F h i) (D.arg a.value h i) U :=
      let he := hF _ (D.operand_reachable hv (D.port h i))
      ⟨he.1.const_mul _, fun _ hw => congrArg (_ * ·) (he.2 hw)⟩
    have hvf := hF v hv
    constructor
    · intro u h
      exact congrFun (eq_of_entire hvf.1 differentiable_id
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).input_eq u h))) z
    · intro c h
      exact congrFun (eq_of_entire hvf.1 (differentiable_const _)
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).scalar_eq c h))) z
    · intro k h
      exact congrFun (eq_of_entire hvf.1 ((ha h 0).1.mul (ha h 1).1)
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).mul_eq k h).trans
          (congrArg₂ (· * ·) ((ha h 0).2 hw) ((ha h 1).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_of_entire hvf.1 (differentiable_exp.comp (ha h 0).1)
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).exp_eq k h).trans
          (congrArg exp ((ha h 0).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_of_entire (differentiable_exp.comp hvf.1) (ha h 0).1
        (fun w hw => (congrArg exp (hvf.2 hw)).trans (((a.equation v hv w hw).log_eq k h).trans
          ((ha h 0).2 hw).symm))) z
  · intro z _
    have hout := hF _ D.output_reachable
    exact congrFun (eq_of_entire (hout.1.const_mul _) hf
      (fun w hw => (congrArg (_ * ·) (hout.2 hw)).trans (a.readout w hw))) z

/-- Only the output may lie above the first two charged layers. An entire
readout gives its actual extension, independent of which gate it uses. -/
theorem extend_of_output_layer_le_three {U : Set ℂ} {f : ℂ → ℂ} (a : D.Assignment U f)
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    (hf : Differentiable ℂ f) (hb : D.layer D.output ≤ 3) :
    ∃ b : D.Assignment univ f, ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) U := by
  apply D.entire_assignment_of_extensions a ho hc.nonempty hf
  intro v hv
  by_cases he : v = D.output
  · subst v
    let s : ℂ := D.outputScale
    refine ⟨fun z => s⁻¹ * f z, hf.const_mul _, fun z hz => ?_⟩
    change s⁻¹ * f z = a.value D.output z
    rw [← show s * a.value D.output z = f z from a.readout z hz,
      ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  · have hlt := D.layer_lt_output_of_reachable hv he
    exact D.second_layer_extends a ho hc hU hlog hv (by omega)

theorem extend_polynomial_of_stored_le_three {U : Set ℂ} (p : Polynomial ℂ)
    (a : D.Assignment U (fun z => p.eval z))
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    (hb : D.dag.storedGateCount ≤ 3) :
    ∃ b : D.Assignment univ (fun z => p.eval z),
      ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) U :=
  D.extend_of_output_layer_le_three a ho hc hU hlog (eval_entire p)
    ((D.layer_le_stored _).trans hb)

private theorem polynomial_assignment_on_punctured_of_stored_le_three {U : Set ℂ}
    (p : Polynomial ℂ) (a : D.Assignment U (fun z => p.eval z))
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    (hb : D.dag.storedGateCount ≤ 3) :
    Nonempty (D.Assignment punctured (fun z => p.eval z)) := by
  obtain ⟨b, _⟩ := D.extend_polynomial_of_stored_le_three p a ho hc hU hlog hb
  exact ⟨⟨b.value, fun v hv => (b.holo v hv).mono (subset_univ _),
    fun v hv z _ => b.equation v hv z (mem_univ z), fun z _ => b.readout z (mem_univ z)⟩⟩

theorem polynomial_degree_le_eight_of_stored_le_three (hB : PolynomialExponentialIndependence)
    {U : Set ℂ} (p : Polynomial ℂ) (a : D.Assignment U (fun z => p.eval z))
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    (hb : D.dag.storedGateCount ≤ 3) : p.natDegree ≤ 8 := by
  obtain ⟨b⟩ := D.polynomial_assignment_on_punctured_of_stored_le_three p a ho hc hU hlog hb
  exact (D.polynomial_degree_le_stored hB p b).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb)

theorem extract_product_program_of_stored_le_three (hB : PolynomialExponentialIndependence)
    {U : Set ℂ} (p : Polynomial ℂ) (a : D.Assignment U (fun z => p.eval z))
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U)
    (hb : D.dag.storedGateCount ≤ 3) :
    ∃ n ≤ Nat.card {v // D.IsReachableMul v}, ∃ q : MELArithmetic.Program n,
      ∃ form : MELArithmetic.AffineForm n, q.output form = p := by
  obtain ⟨b⟩ := D.polynomial_assignment_on_punctured_of_stored_le_three p a ho hc hU hlog hb
  exact D.extract_product_program hB p b

end MELCircuit

theorem mel_power16_cost_without_log (hB : PolynomialExponentialIndependence) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hl : ¬ HasLogSection U) :
    melClass.intrinsic U (fun z => z ^ 16) = 4 := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 4)).mpr (mel_iterated_square_upper 4 U)
  · apply Order.add_one_le_of_lt (x := (3 : ℕ∞))
    apply lt_of_not_ge
    rintro h
    obtain ⟨⟨V, D⟩, ⟨a⟩, hb⟩ := (melClass.intrinsic_le_iff (n := 3)).mp h
    let p : Polynomial ℂ := X ^ (16 : ℕ)
    have a' : D.Assignment U (fun z => p.eval z) :=
      { a with readout := fun z hz => by simpa [p] using a.readout z hz }
    have hd := D.polynomial_degree_le_eight_of_stored_le_three hB p a' ho hc hU hl hb
    simp [p] at hd

theorem mel_power16_domain_cost (hB : PolynomialExponentialIndependence) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) :
    (HasLogSection U ∧ melClass.intrinsic U (fun z => z ^ 16) = 2) ∨
      (¬ HasLogSection U ∧ melClass.intrinsic U (fun z => z ^ 16) = 4) := by
  by_cases h : HasLogSection U
  · exact Or.inl ⟨h, (mel_power_two_cost_iff_log (by decide) ho hc hU).mpr h⟩
  · exact Or.inr ⟨h, mel_power16_cost_without_log hB ho hc hU h⟩

#print axioms MELCircuit.extend_polynomial_of_stored_le_three
#print axioms mel_power16_domain_cost

end Incidence
