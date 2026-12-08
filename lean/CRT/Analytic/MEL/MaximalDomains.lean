module

public import CRT.Analytic.MEL.Classification
public import CRT.Analytic.MEL.PowerLowerBounds
public import CRT.Analytic.Sections.Results.PuncturedLog
public import CRT.Analytic.MEL.Results.PowerEightUpper

@[expose] public section

namespace Incidence

open Set Complex Polynomial
open scoped ENat Topology

private theorem entire_eq {U : Set ℂ} {f g : ℂ → ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (he : EqOn f g U) : f = g := by
  obtain ⟨z, hz⟩ := hn
  have hf' : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
  have hg' : AnalyticOnNhd ℂ g univ := fun x _ => hg.analyticAt x
  exact hf'.eq_of_eventuallyEq hg' (Filter.mem_of_superset (ho.mem_nhds hz) he)

private theorem exp_monomial_not_power {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    {c d : ℂ} {k m : ℕ} (hk : k < m) :
    ¬ EqOn (fun z : ℂ => c * z ^ k * exp (d * z)) (fun z => z ^ m) U := by
  intro he
  have hall := entire_eq ho hn (by fun_prop) (by fun_prop) he
  have hsub : EqOn (fun z : ℂ => c * exp (d * z)) (fun z => z ^ (m - k)) punctured := by
    intro z hz
    have hh := congrFun hall z
    change c * z ^ k * exp (d * z) = z ^ m at hh
    apply mul_left_cancel₀ (pow_ne_zero k (show z ≠ 0 from hz))
    calc
      z ^ k * (c * exp (d * z)) = z ^ m := by rw [← hh]; ring
      _ = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
  have hzero := congrFun (entire_eq punctured_open ⟨1, punctured_one⟩
    (by fun_prop) (by fun_prop) hsub) 0
  have hc : c = 0 := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hk)] using hzero
  have hone := congrFun hall 1
  simp [hc] at hone

private theorem exp_power_not_exp_monomial {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty)
    {a c d : ℂ} (ha : a ≠ 0) {k m : ℕ} (hm : 1 < m) :
    ¬ EqOn (fun z : ℂ => exp (a * z ^ m)) (fun z => c * z ^ k * exp (d * z)) U := by
  intro he
  have hall := entire_eq ho hn (by fun_prop) (by fun_prop) he
  have hzero := congrFun hall 0
  have hk : k = 0 := by
    by_contra h
    simp [zero_pow h, zero_pow (by omega : m ≠ 0)] at hzero
  have hc : c = 1 := by
    simpa [hk, zero_pow (by omega : m ≠ 0)] using hzero.symm
  let g := fun z : ℂ => a * z ^ m - d * z
  have he' : EqOn (exp ∘ g) (fun _ => 1) univ := by
    intro z _
    have h := congrFun hall z
    change exp (a * z ^ m) = c * z ^ k * exp (d * z) at h
    change exp (a * z ^ m - d * z) = 1
    rw [exp_sub, h, hk, hc]
    simp [exp_ne_zero]
  have hd : Differentiable ℂ g := by unfold g; fun_prop
  have hder (z : ℂ) : deriv g z = 0 := by
    simpa using log_mul_deriv isOpen_univ (mem_univ z) (hd z) he' (hasDerivAt_const z (1 : ℂ))
  have hdiff : EqOn g (fun _ => 0) univ := isOpen_univ.eqOn_of_deriv_eq
    isPreconnected_univ hd.differentiableOn (differentiableOn_const _)
    (fun z _ => by simp [hder z]) (mem_univ 0) (by simp [g, zero_pow (by omega : m ≠ 0)])
  have hp : C a * X ^ m = C d * (X : ℂ[X]) := by
    apply polynomial_eq_of_open isOpen_univ ⟨0, mem_univ 0⟩
    intro z _
    simpa only [eval_mul, eval_C, eval_pow, eval_X] using
      sub_eq_zero.mp (hdiff (mem_univ z))
  have h := natDegree_C_mul_X_pow_le d 1
  rw [pow_one, ← hp, natDegree_C_mul_X_pow _ _ ha] at h
  omega

namespace MELCircuit

variable {V : Type} [Fintype V] (D : MELCircuit V)
variable {U : Set ℂ} {f : ℂ → ℂ}

/-- On a connected log-free domain, every reachable first-layer value is
the restriction of an entire exponential-monomial. -/
private theorem first_layer_without_log (a : D.Assignment U f) (ho : IsOpen U)
    (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U) {v : V}
    (hv : D.dag.Reachable v) (hb : D.layer v ≤ 1) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧ EqOn (a.value v) (fun z => c * z ^ k * exp (d * z)) U := by
  apply D.first_layer_form_of_constant_logs a _ hv hb
  intro c k l hk hl he
  obtain ⟨x, hx⟩ := hc.nonempty
  interval_cases k
  · have hder (z : ℂ) (hz : z ∈ U) : deriv l z = 0 := by
      have hd := (hl z hz).differentiableAt (ho.mem_nhds hz)
      simpa using (log_monomial_deriv ho hz (hU hz) hd he).deriv
    exact ⟨l x, ho.eqOn_of_deriv_eq hc.isPreconnected hl
      (differentiableOn_const (l x)) (fun z hz => by simp [hder z hz]) hx rfl⟩
  · have hcz : c ≠ 0 := by
      intro hh
      have hz := he hx
      simp [hh, Function.comp_apply, exp_ne_zero] at hz
    exfalso
    apply hlog
    refine ⟨fun z => l z - log c, hl.sub (differentiableOn_const _), fun z hz => ?_⟩
    change exp (l z - log c) = z
    rw [exp_sub, show exp (l z) = c * z ^ 1 from he hz, exp_log hcz, pow_one]
    exact mul_div_cancel_left₀ z hcz

theorem first_arg_without_log (a : D.Assignment U f) (ho : IsOpen U)
    (hc : IsConnected U) (hU : U ⊆ punctured) (hlog : ¬ HasLogSection U) {v op n}
    (hv : D.dag.Reachable v) (h : D.dag.node v = .gate op n) (hb : D.layer v ≤ 2)
    (i : Fin op.arity) :
    ∃ (c d : ℂ) (k : ℕ), k ≤ 2 ∧ EqOn (D.arg a.value h i) (fun z => c * z ^ k * exp (d * z)) U := by
  have ht := D.operand_layer_lt h (D.port h i)
  obtain ⟨c, d, k, hk, he⟩ := D.first_layer_without_log a ho hc hU hlog
    (D.operand_reachable hv (D.port h i)) (by omega)
  refine ⟨(D.scale v (D.port h i) : ℂ) * c, d, k, hk, fun z hz => ?_⟩
  simp only [arg, he hz, mul_assoc]

end MELCircuit

/-- The full stored-two MEL budget for a power of degree greater than four
on a connected punctured open is equivalent to a coordinate log section. -/
theorem mel_power_within_two_iff_log {m : ℕ} (hm : 4 < m) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) :
    melClass.Within U (fun z => z ^ m) 2 ↔ HasLogSection U := by
  refine ⟨?_, mel_power_within_two_of_log (by omega)⟩
  rintro ⟨⟨V, D⟩, ⟨a⟩, hbudget⟩
  by_contra hlog
  let v := D.output
  let s : ℂ := D.outputScale
  have hs : s ≠ 0 := Units.ne_zero _
  have hv : D.dag.Reachable v := D.output_reachable
  have hb : D.layer v ≤ 2 := (D.layer_le_stored _).trans hbudget
  have hout : EqOn (fun z => s * a.value v z) (fun z => z ^ m) U := a.readout
  have hleaf (hl : D.IsLeaf v) : False := by
    obtain ⟨c, k, hk, he⟩ := D.leaf_monomial a hv hl
    apply exp_monomial_not_power ho hc.nonempty (c := s * c) (d := 0) (by omega : k < m)
    intro z hz
    simpa [he hz, mul_assoc] using hout hz
  cases h : D.dag.node v with
  | input u => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | scalar c => exact hleaf (by simp [MELCircuit.IsLeaf, h])
  | gate op n =>
    cases op with
    | mul =>
      obtain ⟨c, d, k, hk, he⟩ := D.first_arg_without_log a ho hc hU hlog hv h hb 0
      obtain ⟨b, e, j, hj, hf⟩ := D.first_arg_without_log a ho hc hU hlog hv h hb 1
      apply exp_monomial_not_power ho hc.nonempty (c := s * c * b)
        (d := d + e) (by omega : k + j < m)
      intro z hz
      calc
        s * c * b * z ^ (k + j) * exp ((d + e) * z) =
            s * (D.arg a.value h 0 z * D.arg a.value h 1 z) := by
          rw [he hz, hf hz, pow_add, add_mul, exp_add]
          ring
        _ = z ^ m := by rw [← (a.equation v hv z hz).mul_eq n h]; exact hout hz
    | exp =>
      obtain ⟨c, d, k, _, he⟩ := D.first_arg_without_log a ho hc hU hlog hv h hb 0
      have he' : EqOn (fun z : ℂ => s * exp (c * z ^ k * exp (d * z))) (fun z => z ^ m) U := by
        intro z hz
        change s * exp (c * z ^ k * exp (d * z)) = z ^ m
        rw [← show D.arg a.value h 0 z = c * z ^ k * exp (d * z) from he hz,
          ← (a.equation v hv z hz).exp_eq n h]
        exact hout hz
      have hzero := congrFun (entire_eq ho hc.nonempty (by fun_prop) (by fun_prop) he') 0
      exact (mul_ne_zero hs (exp_ne_zero _)) (hzero.trans (zero_pow (by omega)))
    | log =>
      obtain ⟨c, d, k, _, he⟩ := D.first_arg_without_log a ho hc hU hlog hv h hb 0
      apply exp_power_not_exp_monomial ho hc.nonempty (inv_ne_zero hs) (by omega : 1 < m)
        (c := c) (d := d) (k := k)
      intro z hz
      have hval : s⁻¹ * z ^ m = a.value v z := by
        rw [← show s * a.value v z = z ^ m from hout hz, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      change exp (s⁻¹ * z ^ m) = c * z ^ k * exp (d * z)
      rw [hval, (a.equation v hv z hz).log_eq n h]
      exact he hz

theorem no_log_section_of_circle {U : Set ℂ} (ho : IsOpen U) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ t, circleMap 0 R t ∈ U) : ¬ HasLogSection U := by
  rintro ⟨l, hl, he⟩
  have h := log_monomial_exponent_zero_of_circle ho hR hcircle (c := 1) (k := 1) hl
    (fun x hx => by simpa using he hx)
  omega

/-- A proper open enlargement in the punctured plane of the principal slit
cannot carry a logarithm of the coordinate. -/
theorem slitPlane_maximal_log {U : Set ℂ} (ho : IsOpen U) (hU : U ⊆ punctured)
    (hsub : slitPlane ⊆ U) (hl : HasLogSection U) : U = slitPlane := by
  apply Subset.antisymm _ hsub
  intro z hz
  by_contra hslit
  let R := ‖z‖
  have hR : 0 < R := norm_pos_iff.mpr (hU hz)
  have hcut {w : ℂ} (hw : w ∈ Metric.sphere 0 R) (h : w ∉ slitPlane) : w = -(R : ℂ) := by
    have hsubset : ({w} : Set ℂ) ⊆ Metric.sphere 0 R := singleton_subset_iff.mpr hw
    by_contra hne
    have hn : (-(R : ℂ)) ∉ ({w} : Set ℂ) := by simpa [eq_comm] using hne
    exact h ((subset_slitPlane_iff_of_subset_sphere hsubset).mpr hn (mem_singleton w))
  have hzcut : z = -(R : ℂ) := hcut (by simp [R]) hslit
  apply no_log_section_of_circle ho hR _ hl
  intro t
  by_cases h : circleMap 0 R t ∈ slitPlane
  · exact hsub h
  · have hsphere : circleMap 0 R t ∈ Metric.sphere 0 R := by
      simp [norm_circleMap_zero, abs_of_pos hR]
    rw [hcut hsphere h, ← hzcut]
    exact hz

theorem mel_power_within_two_slitPlane {m : ℕ} (hm : m ≠ 0) :
    melClass.Within slitPlane (fun z => z ^ m) 2 :=
  mel_power_within_two_of_log hm
    ⟨log, fun _ hz => (analyticAt_id.clog hz).differentiableAt.differentiableWithinAt,
      fun _ hz => exp_log (slitPlane_ne_zero hz)⟩

theorem mel_power_slitPlane_maximal_two {m : ℕ} (hm : 4 < m) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) (hsub : slitPlane ⊆ U)
    (h : melClass.Within U (fun z => z ^ m) 2) : U = slitPlane :=
  slitPlane_maximal_log ho hU hsub ((mel_power_within_two_iff_log hm ho hc hU).mp h)

theorem mel_power_two_cost_iff_log {m : ℕ} (hm : 4 < m) {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hU : U ⊆ punctured) :
    melClass.intrinsic U (fun z => z ^ m) = 2 ↔ HasLogSection U := by
  refine ⟨fun h => (mel_power_within_two_iff_log hm ho hc hU).mp
    ((melClass.intrinsic_le_iff (n := 2)).mp h.le), fun h => ?_⟩
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 2)).mpr (mel_power_within_two_of_log (by omega) h)
  · apply Order.add_one_le_of_lt (x := (1 : ℕ∞))
    exact lt_of_not_ge (fun h₁ => mel_power_local_lower (by omega : 2 < m) ho hc.nonempty hU
      ((melClass.intrinsic_le_iff (n := 1)).mp h₁))

theorem mel_power8_cost_without_log {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (hU : U ⊆ punctured) (h : ¬ HasLogSection U) :
    melClass.intrinsic U (fun z => z ^ 8) = 3 := by
  apply le_antisymm
  · exact (melClass.intrinsic_le_iff (n := 3)).mpr (mel_power8_global_upper U)
  · apply Order.add_one_le_of_lt (x := (2 : ℕ∞))
    exact lt_of_not_ge (fun h₂ => h ((mel_power_within_two_iff_log (by decide) ho hc hU).mp
      ((melClass.intrinsic_le_iff (n := 2)).mp h₂)))

theorem mel_power8_cost_of_circle {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (hU : U ⊆ punctured) {R : ℝ} (hR : 0 < R) (hcircle : ∀ t, circleMap 0 R t ∈ U) :
    melClass.intrinsic U (fun z => z ^ 8) = 3 :=
  mel_power8_cost_without_log ho hc hU (no_log_section_of_circle ho hR hcircle)

theorem principal_slit_connected : IsConnected slitPlane := by
  let S := expOpenPartialHomeomorph.source
  have hc : Convex ℝ S := (convex_Ioo (-Real.pi) Real.pi).linear_preimage imCLM.toLinearMap
  have hn : S.Nonempty := ⟨0, by
    change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
    simp [Real.pi_pos]⟩
  have hi := (hc.isConnected hn).image exp continuous_exp.continuousOn
  rw [show exp '' S = slitPlane from expOpenPartialHomeomorph.image_source_eq_target] at hi
  exact hi

#print axioms mel_power_within_two_iff_log
#print axioms mel_power_slitPlane_maximal_two

end Incidence
