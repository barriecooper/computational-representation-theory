module

public import CRT.Analytic.MEL.Classification
public import CRT.Analytic.Sections.Log
public import CRT.Representations.Sections.PolynomialLocalGlobal

@[expose] public section

namespace Incidence
open Set Complex Polynomial
open scoped ENat Topology

private theorem entire_eq_of_open {U : Set ℂ} {f g : ℂ → ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) (he : EqOn f g U) : f = g := by
  obtain ⟨x, hx⟩ := hn
  exact hf.eq_of_eventuallyEq hg (Filter.mem_of_superset (ho.mem_nhds hx) he)

private theorem analytic_monomial (c : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ => c * x ^ k) univ :=
  fun _ _ => analyticAt_const.mul (analyticAt_id.pow k)

private theorem monomial_not_larger_power {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    {c : ℂ} {k m : ℕ} (hk : k < m) :
    ¬ EqOn (fun x => c * x ^ k) (fun x : ℂ => x ^ m) U := by
  intro he
  have hp : C c * X ^ k = (X : ℂ[X]) ^ m :=
    polynomial_eq_of_open ho hn (fun x hx => by simpa using he hx)
  have hd := natDegree_C_mul_X_pow_le c k
  rw [hp, natDegree_X_pow] at hd
  omega

theorem mel_power_zero_budget_lower {m : ℕ} (hm : 1 < m) {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) : ¬ melClass.Within U (fun z => z ^ m) 0 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  have hleaf : D.IsLeaf D.output := by
    cases h : D.dag.node D.output with
    | input u => simp [MELCircuit.IsLeaf, h]
    | scalar c => simp [MELCircuit.IsLeaf, h]
    | gate op n =>
      exact False.elim ((not_lt_of_ge ((D.layer_le_stored _).trans hc)) (D.layer_pos h))
  obtain ⟨c, k, hk, he⟩ := D.leaf_monomial a D.output_reachable hleaf
  refine monomial_not_larger_power ho hn (c := (D.outputScale : ℂ) * c) (hk.trans_lt hm) ?_
  intro z hz
  simpa [he hz, mul_assoc] using a.readout z hz

private theorem exp_power_not_monomial {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) {s c : ℂ} (hs : s ≠ 0) {k m : ℕ} (hm : m ≠ 0) :
    ¬ EqOn (fun x => exp (s * x ^ m)) (fun x : ℂ => c * x ^ k) U := by
  intro he
  have hp : C (s * (m : ℂ)) * X ^ m = C (k : ℂ) := by
    apply polynomial_eq_of_open ho hn
    intro x hx
    have hnz : x ≠ 0 := hU hx
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hd := (hasDerivAt_pow (j + 1) x).const_mul s
    have hl := log_monomial_deriv ho hx hnz hd.differentiableAt he
    have hz := (eq_div_iff hnz).mp (hd.unique hl)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    simp only [Nat.add_sub_cancel] at hz
    rw [pow_succ]
    linear_combination hz
  have hd := congrArg natDegree hp
  rw [natDegree_C_mul_X_pow _ _ (mul_ne_zero hs (by exact_mod_cast hm)), natDegree_C] at hd
  omega

theorem mel_power_local_lower {m : ℕ} (hmgt : 2 < m) {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (hU : U ⊆ punctured) :
    ¬ melClass.Within U (fun x => x ^ m) 1 := by
  rintro ⟨⟨V, D⟩, ⟨a⟩, hc⟩
  let v := D.output
  let s : ℂ := D.outputScale
  have hs : s ≠ 0 := Units.ne_zero _
  have hv : D.dag.Reachable v := D.output_reachable
  have hb : D.layer v ≤ 1 := (D.layer_le_stored _).trans hc
  have hout : EqOn (fun x => s * a.value v x) (fun x => x ^ m) U := a.readout
  have hleaf (hl : D.IsLeaf v) : False := by
    obtain ⟨c, k, hk, hm⟩ := D.leaf_monomial a hv hl
    apply monomial_not_larger_power ho hn (c := s * c) (by omega : k < m)
    intro x hx
    simpa [hm hx, mul_assoc] using hout hx
  cases h : D.dag.node v with
  | input u => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | scalar c => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | gate op n =>
    have he := a.equation v hv
    cases op with
    | mul =>
      obtain ⟨c, k, hk, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      obtain ⟨d, j, hj, hd⟩ := D.leaf_arg_monomial a hv h hb 1
      apply monomial_not_larger_power ho hn (c := s * c * d) (by omega : k + j < m)
      intro x hx
      calc
        (s * c * d) * x ^ (k + j) = s * (D.arg a.value h 0 x * D.arg a.value h 1 x) := by
          rw [hm hx, hd hx, pow_add]
          ring
        _ = x ^ m := by rw [← (he x hx).mul_eq n h]; exact hout hx
    | exp =>
      obtain ⟨c, k, _, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      have hh : EqOn (fun x => s * exp (c * x ^ k)) (fun x : ℂ => x ^ m) U := by
        intro x hx
        have hm' : D.arg a.value h 0 x = c * x ^ k := hm hx
        change s * exp (c * x ^ k) = x ^ m
        rw [← hm', ← (he x hx).exp_eq n h]
        exact hout hx
      have hall := entire_eq_of_open ho hn
        (fun x hx => analyticAt_const.mul ((analytic_monomial c k x hx).cexp))
        (fun _ _ => analyticAt_id.pow m) hh
      have hz := congrFun hall 0
      exact (mul_ne_zero hs (exp_ne_zero _)) (hz.trans (zero_pow (by omega)))
    | log =>
      obtain ⟨c, k, _, hm⟩ := D.leaf_arg_monomial a hv h hb 0
      apply exp_power_not_monomial ho hn hU (inv_ne_zero hs) (c := c) (k := k) (by omega : m ≠ 0)
      intro x hx
      have hout' : s * a.value v x = x ^ m := hout hx
      have ha : s⁻¹ * x ^ m = a.value v x := by
        rw [← hout', ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      change exp (s⁻¹ * x ^ m) = c * x ^ k
      rw [ha, (he x hx).log_eq n h]
      exact hm hx

end Incidence
