module

public import CRT.Analytic.MEL.MultivariateCircuit

@[expose] public section

namespace Incidence.MELMultivariate

open Set Complex Metric

theorem coordinateDomain_open (S : Finset (Fin r)) : IsOpen (coordinateDomain S) := by
  have h : coordinateDomain S = ⋂ j ∈ S, {z : MELCoordinates r | z j ≠ 0} := by
    ext z
    simp [coordinateDomain]
  rw [h]
  exact isOpen_biInter_finset fun j _ => isOpen_ne_fun (continuous_apply j) continuous_const

theorem coordinateDomain_mono {S T : Finset (Fin r)} (h : S ⊆ T) :
    coordinateDomain T ⊆ coordinateDomain S :=
  fun _ hz j hj => hz j (h hj)

private theorem analytic_reset (i : Fin r) (t : ℂ) :
    Differentiable ℂ (fun x : MELCoordinates r => Function.update x i t) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simpa only [Function.update_of_ne h] using
      (differentiable_apply j : Differentiable ℂ (fun x : MELCoordinates r => x j))

private theorem update_ball {x y : MELCoordinates r} {δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ ball x δ) {i : Fin r} {t : ℂ} (ht : t ∈ ball (x i) δ) :
    Function.update y i t ∈ ball x δ := by
  rw [ball_pi x hδ] at hy ⊢
  intro j hj
  by_cases h : j = i
  · subst j
    simpa using ht
  · simpa only [Function.update_of_ne h] using hy j hj

/-- At an added point, match the entire slice log to a local logarithm of G
at one common nonzero coordinate. This produces a jointly holomorphic germ. -/
theorem extend_coordinate_log {S : Finset (Fin r)} (i : Fin r) (hi : i ∈ S) {G L : MELCoordinates r → ℂ}
    (hG : Differentiable ℂ G) (hL : DifferentiableOn ℂ L (coordinateDomain S))
    (he : EqOn (exp ∘ L) G (coordinateDomain S)) :
    ∃ F, DifferentiableOn ℂ F (coordinateDomain (S.erase i)) ∧
      EqOn F L (coordinateDomain S) ∧ EqOn (exp ∘ F) G (coordinateDomain (S.erase i)) := by
  classical
  let larger := coordinateDomain (S.erase i)
  have hsub : coordinateDomain S ⊆ larger := coordinateDomain_mono (Finset.erase_subset _ _)
  let H (x : MELCoordinates r) : ℂ → ℂ := if hx : x ∈ larger then
    (slice_extension (i := i) hG hL he hx).choose else 0
  have hH (x : MELCoordinates r) (hx : x ∈ larger) :
      Differentiable ℂ (H x) ∧ EqOn (H x) (fun t => L (Function.update x i t)) punctured ∧
      exp ∘ H x = fun t => G (Function.update x i t) := by
    simpa only [H, dite_eq_left hx] using (slice_extension (i := i) hG hL he hx).choose_spec
  let F (x : MELCoordinates r) := H x (x i)
  refine ⟨F, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · intro x hx
    obtain ⟨U, ho, hmem, _, K, hK, hKe⟩ :=
      local_log_section (operand_nonzero_after_erase (i := i) hG hL he hx)
    have hnb := ((ho.preimage hG.continuous).inter (coordinateDomain_open _)).mem_nhds
      (show x ∈ G ⁻¹' U ∩ larger from ⟨hmem, hx⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnb
    obtain ⟨t₀, ht₀, htball⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty
      (ball (x i) δ) isOpen_ball ⟨x i, mem_ball_self hδ⟩
    let R := fun y : MELCoordinates r => Function.update y i t₀
    let chart := K ∘ G
    let J := fun y => chart y + (L (R y) - chart (R y))
    have hc : DifferentiableOn ℂ chart (ball x δ) :=
      hK.comp hG.differentiableOn (fun y hy => (hball hy).1)
    have hr : MapsTo R (ball x δ) (ball x δ) := fun y hy => update_ball hδ hy ht₀
    have hm : MapsTo R (ball x δ) (coordinateDomain S) :=
      fun y hy => mem_domain_update (hball hy).2 htball
    have hj : DifferentiableOn ℂ J (ball x δ) :=
      hc.add ((hL.comp (analytic_reset i t₀).differentiableOn hm).sub
        (hc.comp (analytic_reset i t₀).differentiableOn hr))
    have hEq : EqOn F J (ball x δ) := by
      intro y hy
      have hY := hH y (hball hy).2
      let k := fun t => chart (Function.update y i t)
      have hk : DifferentiableOn ℂ k (ball (x i) δ) :=
        hc.comp (differentiable_slice y i).differentiableOn (fun _ ht => update_ball hδ hy ht)
      have heq : EqOn (exp ∘ (fun t => H y t - k t)) (fun _ => 1) (ball (x i) δ) := by
        intro t ht
        have h₁ : exp (H y t) = G (Function.update y i t) := congrFun hY.2.2 t
        have h₂ : exp (k t) = G (Function.update y i t) := hKe (hball (update_ball hδ hy ht)).1
        change exp (H y t - k t) = 1
        rw [exp_sub, h₁, h₂, div_self (operand_nonzero_after_erase (i := i) hG hL he
          (hball (update_ball hδ hy ht)).2)]
      have hd : DifferentiableOn ℂ (fun t => H y t - k t) (ball (x i) δ) :=
        hY.1.differentiableOn.sub hk
      have hder : ∀ t ∈ ball (x i) δ, deriv (fun t => H y t - k t) t = deriv (fun _ : ℂ => H y t₀ - k t₀) t := by
        intro t ht
        have hh := log_mul_deriv isOpen_ball ht
          ((hd t ht).differentiableAt (isOpen_ball.mem_nhds ht)) heq (hasDerivAt_const t (1 : ℂ))
        simpa using hh
      have ha := isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball hd (differentiableOn_const _)
        hder ht₀ rfl
      have hyi : y i ∈ ball (x i) δ := by
        rw [ball_pi x hδ] at hy
        exact hy i (mem_univ i)
      have he' := ha hyi
      change H y (y i) - chart (Function.update y i (y i)) =
        H y t₀ - chart (R y) at he'
      rw [Function.update_eq_self, hY.2.1 htball] at he'
      change H y (y i) = chart y + (L (R y) - chart (R y))
      linear_combination he'
    have hnear : F =ᶠ[nhds x] J := Filter.mem_of_superset (ball_mem_nhds x hδ) hEq
    exact ((hj x (mem_ball_self hδ)).differentiableAt (ball_mem_nhds x hδ)
      |>.congr_of_eventuallyEq hnear |>.differentiableWithinAt)
  · simpa only [F, Function.update_eq_self] using (hH x (hsub hx)).2.1 (hx i hi)
  · simpa only [F, Function.comp_apply, Function.update_eq_self] using congrFun (hH x hx).2.2 (x i)

/-- Fill the finitely many punctured coordinates while preserving the original
branch at each step. -/
theorem extend_log_from_coordinateDomain (S : Finset (Fin r)) {G L : MELCoordinates r → ℂ}
    (hG : Differentiable ℂ G) (hL : DifferentiableOn ℂ L (coordinateDomain S))
    (he : EqOn (exp ∘ L) G (coordinateDomain S)) :
    ∃ F, Differentiable ℂ F ∧ EqOn F L (coordinateDomain S) ∧ exp ∘ F = G := by
  induction S using Finset.induction_on generalizing L with
  | empty =>
    have h : coordinateDomain (∅ : Finset (Fin r)) = univ := by ext; simp [coordinateDomain]
    rw [h] at hL he ⊢
    exact ⟨L, differentiableOn_univ.mp hL, fun _ _ => rfl, funext fun _ => he (mem_univ _)⟩
  | @insert i S hi ih =>
    obtain ⟨K, hK, hKL, hKe⟩ := extend_coordinate_log i (Finset.mem_insert_self i S) hG hL he
    rw [Finset.erase_insert hi] at hK hKe
    obtain ⟨F, hF, hFK, hFe⟩ := ih hK hKe
    exact ⟨F, hF, (hFK.mono (coordinateDomain_mono (Finset.subset_insert i S))).trans hKL, hFe⟩

/-- In two coordinates the extension supplies a logarithm at their
intersection, even though neither coordinate vanishes on the starting domain. -/
example {G L : MELCoordinates 2 → ℂ} (hG : Differentiable ℂ G)
    (hL : DifferentiableOn ℂ L (coordinateDomain Finset.univ))
    (he : EqOn (exp ∘ L) G (coordinateDomain Finset.univ)) : G 0 ≠ 0 := by
  obtain ⟨F, _, _, hF⟩ := extend_log_from_coordinateDomain Finset.univ hG hL he
  rw [← congrFun hF 0]
  exact exp_ne_zero (F 0)

/-- A zero operand is impossible even at a single point of the torus. -/
example (L : MELCoordinates 2 → ℂ) :
    ¬ EqOn (exp ∘ L) (fun _ => 0) (coordinateDomain Finset.univ) := by
  intro h
  have h₁ : (1 : MELCoordinates 2) ∈ coordinateDomain Finset.univ := by
    intro j _
    simp
  exact exp_ne_zero (L 1) (h h₁)

#print axioms extend_coordinate_log
#print axioms extend_log_from_coordinateDomain

end Incidence.MELMultivariate



namespace Incidence.MELMultivariateCircuit

open Set Complex MELMultivariate

variable {V : Type} [Fintype V] (D : MELMultivariateCircuit r V)

/-- Only reachable wires are extended. The rank induction establishes existence
per wire, and uniqueness from agreement on the coordinate domain aligns the choices. -/
theorem extend_reachable (S : Finset (Fin r)) {f : MELCoordinates r → ℂ} (a : D.Assignment (coordinateDomain S) f) (hf : Differentiable ℂ f) :
    ∃ b : D.Assignment univ f, ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) (coordinateDomain S) := by
  classical
  have eq_on_domain {f g : MELCoordinates r → ℂ} (hfd : Differentiable ℂ f)
      (hgd : Differentiable ℂ g) (he : EqOn f g (coordinateDomain S)) : f = g :=
    entire_eq_of_open hfd hgd (coordinateDomain_open S)
      ⟨1, fun _ _ => one_ne_zero⟩ he
  have hex (v : V) (hv : D.dag.Reachable v) :
      ∃ F : MELCoordinates r → ℂ, Differentiable ℂ F ∧ EqOn F (a.value v) (coordinateDomain S) := by
    induction hn : (D.dag.rank v).val using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      have argExt {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
          ∃ G : MELCoordinates r → ℂ, Differentiable ℂ G ∧ EqOn G (D.arg a.value h i) (coordinateDomain S) := by
        have hlt : (D.dag.rank (D.dag.operand v (D.port h i))).val < n := by
          rw [← hn]
          exact D.dag.operand_lt v (D.port h i)
        obtain ⟨F, hFd, hFa⟩ := ih _ hlt _
          (D.operand_reachable hv _) rfl
        exact ⟨fun z => (D.scale v (D.port h i) : ℂ) * F z, hFd.const_mul _,
          fun z hz => congrArg (fun w : ℂ => (D.scale v (D.port h i) : ℂ) * w) (hFa hz)⟩
      cases h : D.dag.node v with
      | input u => exact ⟨fun z => z u, differentiable_apply u, fun z hz => ((a.equation v hv z hz).input_eq u h).symm⟩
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
          obtain ⟨H, hH, hHa, _⟩ := extend_log_from_coordinateDomain S hG (a.holo v hv)
            (fun z hz => ((a.equation v hv z hz).log_eq k h).trans (hGa hz).symm)
          exact ⟨H, hH, hHa⟩
  let F (v : V) := if hv : D.dag.Reachable v then (hex v hv).choose else 0
  have hF (v : V) (hv : D.dag.Reachable v) :
      Differentiable ℂ (F v) ∧ EqOn (F v) (a.value v) (coordinateDomain S) := by
    simpa only [F, dite_eq_left hv] using (hex v hv).choose_spec
  refine ⟨⟨F, fun v hv => (hF v hv).1.differentiableOn, ?_, ?_⟩, fun v hv => (hF v hv).2⟩
  · intro v hv z _
    have ha {op k} (h : D.dag.node v = .gate op k) (i : Fin op.arity) :
        Differentiable ℂ (D.arg F h i) ∧ EqOn (D.arg F h i) (D.arg a.value h i) (coordinateDomain S) :=
      let he := hF _ (D.operand_reachable hv (D.port h i))
      ⟨he.1.const_mul _, fun _ hw => congrArg (_ * ·) (he.2 hw)⟩
    have hvf := hF v hv
    constructor
    · intro u h
      exact congrFun (eq_on_domain hvf.1 (differentiable_apply u)
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).input_eq u h))) z
    · intro c h
      exact congrFun (eq_on_domain hvf.1 (differentiable_const _)
        (fun w hw => (hvf.2 hw).trans ((a.equation v hv w hw).scalar_eq c h))) z
    · intro k h
      exact congrFun (eq_on_domain hvf.1 ((ha h 0).1.mul (ha h 1).1)
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).mul_eq k h).trans
          (congrArg₂ (· * ·) ((ha h 0).2 hw) ((ha h 1).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_on_domain hvf.1 (differentiable_exp.comp (ha h 0).1)
        (fun w hw => (hvf.2 hw).trans (((a.equation v hv w hw).exp_eq k h).trans
          (congrArg exp ((ha h 0).2 hw)).symm))) z
    · intro k h
      exact congrFun (eq_on_domain (differentiable_exp.comp hvf.1) (ha h 0).1
        (fun w hw => (congrArg exp (hvf.2 hw)).trans (((a.equation v hv w hw).log_eq k h).trans
          ((ha h 0).2 hw).symm))) z
  · intro z _
    have hout := hF _ D.output_reachable
    exact congrFun (eq_on_domain (hout.1.const_mul _) hf
      (fun w hw => (congrArg (_ * ·) (hout.2 hw)).trans (a.readout w hw))) z

theorem extend_polynomial (S : Finset (Fin r)) (p : MvPolynomial (Fin r) ℂ)
    (a : D.Assignment (coordinateDomain S) (fun z => MvPolynomial.eval z p)) :
    ∃ b : D.Assignment univ (fun z => MvPolynomial.eval z p),
      ∀ v, D.dag.Reachable v → EqOn (b.value v) (a.value v) (coordinateDomain S) :=
  D.extend_reachable S a (polynomial_differentiable p)

#print axioms extend_polynomial

end Incidence.MELMultivariateCircuit
