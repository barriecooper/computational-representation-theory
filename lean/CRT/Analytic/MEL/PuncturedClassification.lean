module

public import CRT.Analytic.MEL.Classification
public import CRT.Analytic.Sections.Results.PuncturedLog

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

theorem log_scaled_exponential_affine {c d : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l punctured)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k * exp (d * x)) punctured) :
    ∃ b : ℂ, EqOn l (fun x => d * x + b) punctured := by
  let g := fun x => l x - d * x
  have hg : DifferentiableOn ℂ g punctured := hl.sub (differentiableOn_id.const_mul d)
  have hmono : EqOn (exp ∘ g) (fun x => c * x ^ k) punctured := by
    intro x hx
    change exp (l x - d * x) = _
    rw [Complex.exp_sub, show exp (l x) = _ from he hx, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have hk := log_monomial_exponent_zero hg hmono
  subst k
  have hconst : EqOn (exp ∘ g) (fun _ => c) punctured := by
    simpa only [pow_zero, mul_one] using hmono
  have hh : exp (g 1) = c := hconst punctured_one
  have hc : c ≠ 0 := hh ▸ exp_ne_zero (g 1)
  have hdiff : ∀ x ∈ punctured, deriv g x = 0 := by
    intro x hx
    exact (mul_eq_zero.mp (log_mul_deriv punctured_open hx
      ((hg x hx).differentiableAt (punctured_open.mem_nhds hx)) hconst
      (hasDerivAt_const x c))).resolve_left hc
  refine ⟨g 1, fun x hx => ?_⟩
  have hh := punctured_open.eqOn_of_deriv_eq puncturedPlane_connected.isPreconnected
    hg (differentiableOn_const (g 1)) (fun z hz => by simpa using hdiff z hz) punctured_one rfl hx
  change l x - d * x = g 1 at hh
  linear_combination hh


namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)
variable {U : Set ℂ} {f : ℂ → ℂ}

/-- Every reachable value in the first charged layer has this global form.
The complex coefficients stay symbolic, including a possible zero coefficient. -/
theorem first_layer_form (a : D.Assignment punctured f) {v : V}
    (hv : D.dag.Reachable v) (hb : D.layer v ≤ 1) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧
      EqOn (a.value v) (fun x => c * x ^ k * exp (d * x)) punctured := by
  apply D.first_layer_form_of_constant_logs a _ hv hb
  intro c k l _ hl he
  simpa using log_scaled_exponential_affine (c := c) (d := 0) (k := k) hl (by simpa using he)

theorem first_layer_arg_form (a : D.Assignment punctured f) {v op n}
    (hv : D.dag.Reachable v) (h : D.dag.node v = .gate op n) (hb : D.layer v ≤ 2)
    (i : Fin op.arity) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧
      EqOn (D.arg a.value h i) (fun x => c * x ^ k * exp (d * x)) punctured := by
  have ht := D.operand_layer_lt h (D.port h i)
  obtain ⟨c, d, k, hk, he⟩ := D.first_layer_form a
    (D.operand_reachable hv (D.port h i)) (by omega)
  refine ⟨(D.scale v (D.port h i) : ℂ) * c, d, k, hk, fun x hx => ?_⟩
  simp only [arg, he hx, mul_assoc]

/-- In the second layer every output is zero, or is a power of the input
of exponent at most four times a continuous factor nonzero at the origin. -/
theorem second_layer_form (a : D.Assignment punctured f) {v : V}
    (hv : D.dag.Reachable v) (hb : D.layer v ≤ 2) :
    EqOn (a.value v) 0 punctured ∨ ∃ (k : ℕ) (g : ℂ → ℂ), k ≤ 4 ∧
      Continuous g ∧ g 0 ≠ 0 ∧ EqOn (a.value v) (fun x => x ^ k * g x) punctured := by
  have mono {c : ℂ} {k : ℕ} (hk : k ≤ 4)
      (he : EqOn (a.value v) (fun x => c * x ^ k) punctured) :
      EqOn (a.value v) 0 punctured ∨ ∃ (k : ℕ) (g : ℂ → ℂ), k ≤ 4 ∧
        Continuous g ∧ g 0 ≠ 0 ∧ EqOn (a.value v) (fun x => x ^ k * g x) punctured := by
    by_cases hc : c = 0
    · left
      exact fun x hx => by simpa [hc] using he hx
    · exact Or.inr ⟨k, fun _ => c, hk, continuous_const, hc,
        fun x hx => (he hx).trans (mul_comm _ _)⟩
  have hleaf (hl : D.IsLeaf v) := D.leaf_monomial a hv hl
  have he := a.equation v hv
  cases h : D.dag.node v with
  | input u =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact mono (by omega) hm
  | scalar c =>
    obtain ⟨c, k, hk, hm⟩ := hleaf (by simp [IsLeaf, h])
    exact mono (by omega) hm
  | gate op n =>
    cases op with
    | mul =>
      obtain ⟨c, d, k, hk, hc⟩ := D.first_layer_arg_form a hv h hb 0
      obtain ⟨b, e, j, hj, hd⟩ := D.first_layer_arg_form a hv h hb 1
      have hh (x) (hx : x ∈ punctured) :
          a.value v x = x ^ (k + j) * (c * b * (exp (d * x) * exp (e * x))) := by
        have hmul := (he x hx).mul_eq n h
        rw [hmul, hc hx, hd hx, pow_add]
        ring
      by_cases hz : c * b = 0
      · left
        exact fun x hx => by simpa [hz] using hh x hx
      · refine Or.inr ⟨k + j, _, by omega, ?_, ?_, hh⟩
        · fun_prop
        · simpa using hz
    | exp =>
      obtain ⟨c, d, k, _, hc⟩ := D.first_layer_arg_form a hv h hb 0
      refine Or.inr ⟨0, fun x => exp (c * x ^ k * exp (d * x)), by decide,
        by fun_prop, exp_ne_zero _, fun x hx => ?_⟩
      simpa only [pow_zero, one_mul, hc hx] using (he x hx).exp_eq n h
    | log =>
      obtain ⟨c, d, k, _, hc⟩ := D.first_layer_arg_form a hv h hb 0
      have hh : EqOn (exp ∘ a.value v) (fun x => c * x ^ k * exp (d * x)) punctured := by
        intro x hx
        simpa only [Function.comp_apply, hc hx] using (he x hx).log_eq n h
      obtain ⟨b, hb'⟩ := log_scaled_exponential_affine (a.holo v hv) hh
      by_cases hz : b = 0
      · exact mono (k := 1) (by decide) (by simpa [hz] using hb')
      · exact Or.inr ⟨0, fun x => d * x + b, by decide, by fun_prop, by simpa using hz,
          by simpa using hb'⟩

end MELCircuit

end Incidence
