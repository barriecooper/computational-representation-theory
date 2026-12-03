module

public import Incidence.PrincipalEMLLogDiskPower
import Incidence.PrincipalEMLExhaustion
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Boundary growth for principal logarithm operands on the open radius-one disk. -/

@[expose] public section

namespace Incidence.EMLCircuit

open Complex Metric Set

private theorem oneDisk_eq_ball : oneDisk 1 = ball (1 : ℂ) 1 := by
  ext z
  simp [oneDisk, mem_ball, dist_eq_norm]

private theorem ofReal_mem_oneDisk {x : ℝ} (hx : 0 < x) (hx₂ : x < 2) :
    (x : ℂ) ∈ oneDisk 1 := by
  change ‖(x : ℂ) - 1‖ < 1
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- A positive real restriction of a holomorphic slit-plane map has two-sided quadratic
boundary growth. The proof uses the principal half-logarithm and Schwarz's lemma. -/
theorem slitPlane_boundary_bounds {V : ℂ → ℂ}
    (hV : DifferentiableOn ℂ V (oneDisk 1)) (hslit : MapsTo V (oneDisk 1) slitPlane)
    (hreal : ∀ x : ℝ, 0 < x → x < 2 → (V x).im = 0)
    {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    (V 1).re * (x / (2 - x)) ^ 2 ≤ (V x).re ∧
      (V x).re ≤ (V 1).re * ((2 - x) / x) ^ 2 := by
  let H (z : ℂ) := exp (log (V z) / 2)
  have hH : DifferentiableOn ℂ H (oneDisk 1) :=
    ((hV.clog (fun _ hz => hslit hz)).div_const 2).cexp
  have hpos (z : ℂ) (hz : z ∈ oneDisk 1) : 0 < (H z).re := by
    have ha := neg_pi_lt_arg (V z)
    have hb := arg_lt_pi_iff.mpr ((mem_slitPlane_iff.mp (hslit hz)).imp le_of_lt id)
    have hi : (log (V z) / 2).im = arg (V z) / 2 := by
      rw [← ofReal_ofNat, div_ofReal_im, log_im]
    rw [show (H z).re = _ from exp_re _, hi]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hsq (z : ℂ) (hz : z ∈ oneDisk 1) : H z ^ 2 = V z := by
    rw [show H z = exp (log (V z) / 2) from rfl, pow_two, ← exp_add,
      ← add_div, add_self_div_two, exp_log (slitPlane_ne_zero (hslit hz))]
  have hHreal (y : ℝ) (hy : 0 < y) (hy₂ : y < 2) : (H y).im = 0 := by
    have he := congrArg Complex.im (hsq y (ofReal_mem_oneDisk hy hy₂))
    rw [pow_two, mul_im, hreal y hy hy₂] at he
    rcases mul_eq_zero.mp (show (H y).re * (H y).im = 0 by linarith [he, mul_comm (H y).im (H y).re]) with h | h
    · exact ((hpos y (ofReal_mem_oneDisk hy hy₂)).ne' h).elim
    · exact h
  have h₁ : (1 : ℂ) ∈ oneDisk 1 := by simp [oneDisk]
  have hₓ := ofReal_mem_oneDisk hx (by linarith : x < 2)
  let a := (H 1).re
  let b := (H x).re
  have ha : 0 < a := hpos 1 h₁
  have hb : 0 < b := hpos x hₓ
  have ea : (a : ℂ) = H 1 := Complex.ext rfl (by simpa using (hHreal 1 (by norm_num) (by norm_num)).symm)
  have eb : (b : ℂ) = H x := Complex.ext rfl (hHreal x hx (by linarith)).symm
  let F (z : ℂ) := (H z - a) / (H z + a)
  have hn (z : ℂ) (hz : z ∈ oneDisk 1) : 0 < (H z + a).re := by
    simpa using add_pos (hpos z hz) ha
  have hd : DifferentiableOn ℂ F (oneDisk 1) :=
    (hH.sub_const _).div (hH.add_const _) fun z hz h => (hn z hz).ne' (by simp [h])
  have hf : F 1 = 0 := by simp [F, ea]
  have hm : MapsTo F (oneDisk 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    change ‖(H z - a) / (H z + a)‖ ≤ 1
    have hlt : ‖H z - a‖ ^ 2 < ‖H z + a‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, add_re, ofReal_re,
        sub_im, add_im, ofReal_im, sub_zero, add_zero]
      nlinarith [mul_pos (hpos z hz) ha]
    have hden : 0 < ‖H z + a‖ := norm_pos_iff.mpr fun h => (hn z hz).ne' (by simp [h])
    rw [norm_div, div_le_iff₀ hden, one_mul]
    nlinarith [norm_nonneg (H z - (a : ℂ))]
  rw [oneDisk_eq_ball] at hd hm hₓ
  have hs := Complex.dist_le_dist_of_mapsTo_ball hd (by simpa only [hf] using hm) hₓ
  rw [hf, dist_zero_right, dist_eq_norm] at hs
  change ‖(H x - a) / (H x + a)‖ ≤ ‖(x : ℂ) - 1‖ at hs
  rw [← eb, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ← ofReal_one, ← ofReal_sub,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx₁.le), abs_div, abs_of_pos (add_pos hb ha),
    div_le_iff₀ (add_pos hb ha), abs_le] at hs
  have hl : a * (x / (2 - x)) ≤ b := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 2 - x)]
    nlinarith [hs.1]
  have hu : b ≤ a * ((2 - x) / x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [hs.2]
  rw [← oneDisk_eq_ball] at hₓ
  have hA := congrArg Complex.re (hsq 1 h₁)
  have hB := congrArg Complex.re (hsq x hₓ)
  rw [← ea, ← ofReal_pow, ofReal_re] at hA
  rw [← eb, ← ofReal_pow, ofReal_re] at hB
  rw [← hA, ← hB, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (mul_nonneg ha.le (div_nonneg hx.le (by linarith))) hl 2, pow_le_pow_left₀ hb.le hu 2⟩

variable {W Scalar : Type*} [Fintype W] (C : EMLCircuit W Scalar)
  {s : Scalar → ℂ} {U : Set ℂ}

/-- Full output definedness implies holomorphicity of every reachable wire. -/
theorem DefinedOn.differentiableOn_reachable (h : C.DefinedOn s U)
    {v : W} (hv : C.dag.Reachable v) : DifferentiableOn ℂ (C.value s v) U :=
  fun z hz => (C.analyticAt_value v (C.safe_of_reachable (h z hz) hv)).differentiableAt.differentiableWithinAt

/-- A reachable gate's logarithm operand stays in the slit plane. -/
theorem DefinedOn.mapsTo_right_slitPlane (h : C.DefinedOn s U)
    {v : W} (hv : C.dag.Reachable v) {n : ℕ} (hg : C.dag.node v = .gate () n) :
    MapsTo (C.value s (C.dag.operand v (C.port v hg 1))) U slitPlane :=
  fun _ hz => ((C.safe_gate hg).mp (C.safe_of_reachable (h _ hz) hv)).2.2

/-- A reachable wire takes real values at real inputs in the defined domain. -/
theorem DefinedOn.reachable_value_im_eq_zero (h : C.DefinedOn s U) (hs : ConstantOne s)
    {v : W} (hv : C.dag.Reachable v) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    (C.value s v x).im = 0 :=
  C.value_im_eq_zero hs (ofReal_im x) v (C.safe_of_reachable (h x hx) hv)

/-- At real inputs in the defined domain, a reachable logarithm operand is positive. -/
theorem DefinedOn.right_re_pos (h : C.DefinedOn s U) (hs : ConstantOne s)
    {v : W} (hv : C.dag.Reachable v) {n : ℕ} (hg : C.dag.node v = .gate () n)
    {x : ℝ} (hx : (x : ℂ) ∈ U) :
    0 < (C.value s (C.dag.operand v (C.port v hg 1)) x).re :=
  (mem_slitPlane_iff.mp (h.mapsTo_right_slitPlane C hv hg hx)).resolve_right
    (not_not_intro (h.reachable_value_im_eq_zero C hs
      (C.operand_reachable hv (C.port v hg 1)) hx))

/-- The exponential of the real part of a reachable wire is bounded below
by a positive constant times the square of the distance to zero along the real axis. -/
theorem DefinedOn.exp_re_ge_boundary (h : C.DefinedOn s (oneDisk 1))
    (hs : ConstantOne s) {v : W} (hv : C.dag.Reachable v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x < 1 → c * x ^ 2 ≤ Real.exp (C.value s v x).re := by
  cases hg : C.dag.node v with
  | input a =>
    refine ⟨1, one_pos, fun x hx hx₁ => ?_⟩
    rw [C.value_input hg, ofReal_re, one_mul]
    exact (pow_le_one₀ hx.le hx₁.le).trans (Real.one_le_exp hx.le)
  | scalar a =>
    refine ⟨1, one_pos, fun x hx hx₁ => ?_⟩
    rw [C.value_scalar hg, hs a, one_re, one_mul]
    exact (pow_le_one₀ hx.le hx₁.le).trans (Real.one_le_exp zero_le_one)
  | gate label n =>
    cases label
    let A := C.value s (C.dag.operand v (C.port v hg 0))
    let B := C.value s (C.dag.operand v (C.port v hg 1))
    have hBreach := C.operand_reachable hv (C.port v hg 1)
    have hBslit : MapsTo B (oneDisk 1) slitPlane := h.mapsTo_right_slitPlane C hv hg
    have hBreal (x : ℝ) (hx : 0 < x) (hx₂ : x < 2) : (B x).im = 0 :=
      h.reachable_value_im_eq_zero C hs hBreach (ofReal_mem_oneDisk hx hx₂)
    have hBpos (x : ℝ) (hx : 0 < x) (hx₂ : x < 2) : 0 < (B x).re :=
      h.right_re_pos C hs hv hg (ofReal_mem_oneDisk hx hx₂)
    have hM := hBpos 1 (by norm_num) (by norm_num)
    have hfour : 0 < 4 * (B 1).re := mul_pos (by norm_num) hM
    refine ⟨(4 * (B 1).re)⁻¹, inv_pos.mpr hfour, fun x hx hx₁ => ?_⟩
    have hx₂ : x < 2 := by linarith
    have hz := ofReal_mem_oneDisk hx hx₂
    have hb := hBpos x hx hx₂
    have hnorm : ‖B x‖ = (B x).re := by
      have eq : ((B x).re : ℂ) = B x := Complex.ext rfl (hBreal x hx hx₂).symm
      conv_lhs => rw [← eq, norm_real, Real.norm_eq_abs, abs_of_pos hb]
    have ha := h.reachable_value_im_eq_zero C hs (C.operand_reachable hv (C.port v hg 0)) hz
    have he : (exp (A x)).re = Real.exp (A x).re := by
      rw [exp_re, show (A x).im = 0 from ha, Real.cos_zero, mul_one]
    rw [C.value_gate hg]
    change (4 * (B 1).re)⁻¹ * x ^ 2 ≤ Real.exp ((exp (A x) - log (B x)).re)
    rw [sub_re, he, log_re, hnorm, Real.exp_sub, Real.exp_log hb]
    have hu := (slitPlane_boundary_bounds (h.differentiableOn_reachable C hBreach)
      hBslit hBreal hx hx₁).2
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < x ^ 2)] at hu
    have hsq : (2 - x) ^ 2 ≤ 4 := by nlinarith [mul_pos hx (show 0 < 4 - x by linarith)]
    have hmul := hu.trans (mul_le_mul_of_nonneg_left hsq hM.le)
    apply le_trans _ (div_le_div_of_nonneg_right (Real.one_le_exp (Real.exp_pos _).le) hb.le)
    rw [le_div_iff₀ hb, inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_iff₀ hfour, one_mul, mul_comm (x ^ 2)]
    simpa [mul_comm] using hmul

open Filter Topology

/-- Representation of a power of degree at least two excludes both leaf outputs. -/
theorem Represents.power_output_gate {m : ℕ} (hm : 2 ≤ m) (hs : ConstantOne s)
    (h : C.Represents s (oneDisk 1) (fun z => z ^ m)) :
    ∃ n, C.dag.node C.output = .gate () n := by
  let x : ℝ := 1 / 2
  have hx : 0 < x := by norm_num [x]
  have hx₁ : x < 1 := by norm_num [x]
  have hz := ofReal_mem_oneDisk hx (hx₁.trans (by norm_num))
  have he := Option.some.inj ((C.eval_eq_some_of_safe (h.definedOn C _ hz)).symm.trans (h _ hz))
  change C.value s C.output x = (x : ℂ) ^ m at he
  have hp : x ^ m < x := pow_lt_self_of_lt_one₀ hx hx₁ (by omega)
  cases hg : C.dag.node C.output with
  | input a =>
    rw [C.value_input hg, ← ofReal_pow] at he
    exact (hp.ne (ofReal_injective he).symm).elim
  | scalar a =>
    rw [C.value_scalar hg, hs a, ← ofReal_one, ← ofReal_pow] at he
    exact ((hp.trans hx₁).ne (ofReal_injective he).symm).elim
  | gate label n =>
    cases label
    exact ⟨n, rfl⟩

/-- Along the real radius the final gate has the real exponential-minus-log
identity, and the exponential has both a quadratic lower bound and a logarithmic
upper bound. These bounds also apply at the threshold degree two. -/
theorem Represents.final_power_boundary_bounds {m n : ℕ} (hs : ConstantOne s)
    (h : C.Represents s (oneDisk 1) (fun z => z ^ m))
    (hg : C.dag.node C.output = .gate () n) :
    let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
    let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x < 1 →
      (Y x).im = 0 ∧ (V x).im = 0 ∧ 0 < (V x).re ∧
      Real.exp (Y x).re - Real.log (V x).re = x ^ m ∧
      c * x ^ 2 ≤ Real.exp (Y x).re ∧
      Real.exp (Y x).re ≤ 1 + Real.log (4 * (V 1).re) + 2 * Real.log (1 / x) := by
  dsimp only
  let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
  let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
  have hd := h.definedOn C
  have hy := C.operand_reachable C.output_reachable (C.port C.output hg 0)
  have hv := C.operand_reachable C.output_reachable (C.port C.output hg 1)
  have hvr (x : ℝ) (hx : 0 < x) (hx₂ : x < 2) : (V x).im = 0 :=
    hd.reachable_value_im_eq_zero C hs hv (ofReal_mem_oneDisk hx hx₂)
  have hM : 0 < (V 1).re := hd.right_re_pos C hs C.output_reachable hg (by simp [oneDisk])
  obtain ⟨c, hc, hl⟩ := hd.exp_re_ge_boundary C hs hy
  refine ⟨c, hc, fun x hx hx₁ => ?_⟩
  have hx₂ : x < 2 := by linarith
  have hz := ofReal_mem_oneDisk hx hx₂
  have hr : (Y x).im = 0 := hd.reachable_value_im_eq_zero C hs hy hz
  have hp : 0 < (V x).re := hd.right_re_pos C hs C.output_reachable hg hz
  have he := congrArg Complex.re
    (Option.some.inj ((C.eval_eq_some_of_safe (hd _ hz)).symm.trans (h _ hz)))
  change (C.value s C.output x).re = ((x : ℂ) ^ m).re at he
  rw [C.value_gate hg, ← ofReal_pow, ofReal_re, sub_re] at he
  change (exp (Y x)).re - (log (V x)).re = _ at he
  have hcast : ((V x).re : ℂ) = V x := Complex.ext rfl (hvr x hx hx₂).symm
  rw [exp_re, hr, Real.cos_zero, mul_one, ← hcast, log_ofReal_re] at he
  refine ⟨hr, hvr x hx hx₂, hp, he, hl x hx hx₁, ?_⟩
  have hu := (slitPlane_boundary_bounds (hd.differentiableOn_reachable C hv)
    (hd.mapsTo_right_slitPlane C C.output_reachable hg) hvr hx hx₁).2
  have hratio : (2 - x) / x ≤ 2 / x := div_le_div_of_nonneg_right (by linarith) hx.le
  have hsq := pow_le_pow_left₀ (show 0 ≤ (2 - x) / x by positivity) hratio 2
  have hupper : (V x).re ≤ (4 * (V 1).re) * (1 / x) ^ 2 := by
    refine hu.trans ((mul_le_mul_of_nonneg_left hsq hM.le).trans_eq ?_)
    rw [show 2 / x = 2 * (1 / x) by ring, mul_pow]
    ring
  have hlog := Real.log_le_log hp hupper
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hpow : x ^ m ≤ 1 := pow_le_one₀ hx.le hx₁.le
  linarith

/-- An explicit logarithmic growth bound by a constant multiple of
log(1/x) on the subinterval where log(1/x) is at least one. -/
theorem Represents.final_power_exp_le_log {m n : ℕ} (hs : ConstantOne s)
    (h : C.Represents s (oneDisk 1) (fun z => z ^ m))
    (hg : C.dag.node C.output = .gate () n) :
    let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
    let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
    ∀ x : ℝ, 0 < x → x ≤ Real.exp (-1) →
      Real.exp (Y x).re ≤ (2 + |1 + Real.log (4 * (V 1).re)|) * Real.log (1 / x) := by
  dsimp only
  let A := 1 + Real.log (4 * (C.value s (C.dag.operand C.output (C.port C.output hg 1)) 1).re)
  obtain ⟨_, _, hb⟩ := h.final_power_boundary_bounds C hs hg
  intro x hx hx₁
  have hlt : x < 1 := hx₁.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog : 1 ≤ Real.log (1 / x) := by
    have hl := Real.log_le_log hx hx₁
    rw [Real.log_exp] at hl
    rw [Real.log_div one_ne_zero hx.ne', Real.log_one]
    linarith
  have hupper := (hb x hx hlt).2.2.2.2.2
  change _ ≤ A + 2 * Real.log (1 / x) at hupper
  calc
    _ ≤ A + 2 * Real.log (1 / x) := hupper
    _ ≤ (2 + |A|) * Real.log (1 / x) := by
      nlinarith [le_abs_self A, mul_le_mul_of_nonneg_left hlog (abs_nonneg A)]

/-- Relative cancellation at every point on the positive radius. The power
two case provides a bounded error but no decay from this estimate. -/
theorem Represents.final_power_relative_error {m n : ℕ} (hm : 2 ≤ m)
    (hs : ConstantOne s) (h : C.Represents s (oneDisk 1) (fun z => z ^ m))
    (hg : C.dag.node C.output = .gate () n) :
    let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
    let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x < 1 →
      Real.log (V x).re / Real.exp (Y x).re = 1 - x ^ m / Real.exp (Y x).re ∧
      0 < 1 - Real.log (V x).re / Real.exp (Y x).re ∧
      1 - Real.log (V x).re / Real.exp (Y x).re ≤ (1 / c) * x ^ (m - 2) := by
  dsimp only
  obtain ⟨c, hc, hb⟩ := h.final_power_boundary_bounds C hs hg
  refine ⟨c, hc, fun x hx hx₁ => ?_⟩
  obtain ⟨_, _, _, he, hl, _⟩ := hb x hx hx₁
  let E := Real.exp (C.value s (C.dag.operand C.output (C.port C.output hg 0)) x).re
  have hp : 0 < E := Real.exp_pos _
  change E - _ = _ at he
  have hr : Real.log (C.value s (C.dag.operand C.output (C.port C.output hg 1)) x).re / E =
      1 - x ^ m / E := by
    have heq : Real.log (C.value s (C.dag.operand C.output (C.port C.output hg 1)) x).re =
        E - x ^ m := by linarith
    rw [heq, sub_div, div_self hp.ne']
  have hbound : x ^ m / E ≤ (1 / c) * x ^ (m - 2) := by
    rw [div_le_iff₀ hp]
    calc
      x ^ m = x ^ (m - 2) * x ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hm]
      _ = ((1 / c) * x ^ (m - 2)) * (c * x ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  exact ⟨hr, by rw [hr, sub_sub_cancel]; exact div_pos (pow_pos hx m) hp,
    by rwa [hr, sub_sub_cancel]⟩

/-- Above degree two the ratio tends to one, and the final logarithm
operand is eventually greater than one along the positive radius. -/
theorem Represents.final_power_ratio_tendsto {m n : ℕ} (hm : 2 < m)
    (hs : ConstantOne s) (h : C.Represents s (oneDisk 1) (fun z => z ^ m))
    (hg : C.dag.node C.output = .gate () n) :
    let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
    let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
    Tendsto (fun x : ℝ => Real.log (V x).re / Real.exp (Y x).re)
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧ ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 1 < (V x).re := by
  dsimp only
  let Y := C.value s (C.dag.operand C.output (C.port C.output hg 0))
  let V := C.value s (C.dag.operand C.output (C.port C.output hg 1))
  obtain ⟨c, hc, hb⟩ := h.final_power_relative_error C hm.le hs hg
  obtain ⟨_, _, hgrowth⟩ := h.final_power_boundary_bounds C hs hg
  have hnear := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
  have hlim : Tendsto (fun x : ℝ => (1 / c) * x ^ (m - 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => (1 / c) * x ^ (m - 2)) (𝓝 0)
        (𝓝 ((1 / c) * (0 : ℝ) ^ (m - 2))) :=
      (continuous_const.mul (continuous_id.pow _)).continuousAt
    simpa [zero_pow (show m - 2 ≠ 0 by omega)] using ht.mono_left nhdsWithin_le_nhds
  have herror : Tendsto (fun x : ℝ => x ^ m / Real.exp (Y x).re) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.mono hnear fun x hx => div_nonneg
        (pow_nonneg hx.1.le _) (Real.exp_pos _).le)
      (Filter.Eventually.mono hnear fun x hx => by
        obtain ⟨he, _, hbnd⟩ := hb x hx.1 hx.2
        rwa [he, sub_sub_cancel] at hbnd) hlim
  have hratio : Tendsto (fun x : ℝ => Real.log (V x).re / Real.exp (Y x).re)
      (𝓝[>] 0) (𝓝 1) := by
    apply Tendsto.congr' _ (show Tendsto (fun x : ℝ => 1 - x ^ m / Real.exp (Y x).re)
      (𝓝[>] 0) (𝓝 1) by simpa using tendsto_const_nhds.sub herror)
    exact Filter.Eventually.mono hnear fun _ hx => (hb _ hx.1 hx.2).1.symm
  refine ⟨hratio, ?_⟩
  filter_upwards [hratio.eventually (eventually_gt_nhds zero_lt_one), hnear] with x hx hxx
  exact (Real.log_pos_iff (hgrowth x hxx.1 hxx.2).2.2.1.le).mp
    ((div_pos_iff_of_pos_right (Real.exp_pos _)).mp hx)

private theorem impossible_boundary_power {m : ℕ} (hm : 2 < m) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, 0 < x → x < 1 → c * x ^ 2 ≤ x ^ m) : False := by
  let x := min (c / 2) (1 / 2)
  have hx : 0 < x := lt_min (by positivity) (by norm_num)
  have hx₁ : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hxc : x < c := (min_le_left _ _).trans_lt (by linarith)
  have hp : x ^ m ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx₁.le (by omega)
  have hlt := mul_lt_mul_of_pos_right hxc (pow_pos hx 2)
  apply (not_lt_of_ge ((h x hx hx₁).trans hp))
  convert hlt using 1
  ring

/-- A final pure-exponential gate cannot represent a power of exponent greater than two
on the full radius-one disk. The right operand must have value one on that disk. -/
theorem not_represents_power_final_exp {m n : ℕ} (hm : 2 < m) (hs : ConstantOne s)
    (hg : C.dag.node C.output = .gate () n)
    (hright : ∀ z ∈ oneDisk 1, C.value s (C.dag.operand C.output (C.port C.output hg 1)) z = 1) :
    ¬ C.Represents s (oneDisk 1) (fun z => z ^ m) := by
  intro h
  have hdef := h.definedOn C
  obtain ⟨c, hc, hlower⟩ :=
    hdef.exp_re_ge_boundary C hs (C.operand_reachable C.output_reachable (C.port C.output hg 0))
  refine impossible_boundary_power hm hc fun x hx hx₁ => ?_
  have hz := ofReal_mem_oneDisk hx (by linarith : x < 2)
  have he := Option.some.inj ((C.eval_eq_some_of_safe (hdef _ hz)).symm.trans (h _ hz))
  rw [C.value_gate hg, hright _ hz, log_one, sub_zero] at he
  change exp (C.value s (C.dag.operand C.output (C.port C.output hg 0)) x) = (x : ℂ) ^ m at he
  have hn := congrArg norm he
  rw [norm_exp, ← ofReal_pow, norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hx m)] at hn
  exact (hlower x hx hx₁).trans_eq hn

/-- A reachable wire cannot agree with a multiple of the principal logarithm of
coefficient greater than two, even when agreement is required only on the real radius. -/
theorem DefinedOn.not_reachable_mul_log {m : ℕ} (h : C.DefinedOn s (oneDisk 1))
    (hs : ConstantOne s) (hm : 2 < m) {v : W} (hv : C.dag.Reachable v) :
    ¬ ∀ x : ℝ, 0 < x → x < 1 → C.value s v x = (m : ℂ) * log x := by
  intro hlog
  obtain ⟨c, hc, hlower⟩ := h.exp_re_ge_boundary C hs hv
  refine impossible_boundary_power hm hc fun x hx hx₁ => ?_
  have he := hlower x hx hx₁
  simpa [hlog x hx hx₁, mul_re, natCast_re, natCast_im,
    log_ofReal_re, Real.exp_nat_mul, Real.exp_log hx] using he

private theorem re_pos_of_mem_oneDisk {z : ℂ} (hz : z ∈ oneDisk 1) : 0 < z.re := by
  change ‖z - 1‖ < 1 at hz
  have hre := (abs_le.mp (abs_re_le_norm (z - 1))).1
  rw [sub_re, one_re] at hre
  linarith

private theorem exp_mem_slitPlane_of_im {w : ℂ} (hl : -Real.pi < w.im)
    (hu : w.im < Real.pi) : exp w ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg]
  have harg : arg (exp w) = w.im := by
    simpa only [log_im] using congrArg Complex.im (log_exp hl hu.le)
  exact ⟨harg.trans_ne hu.ne, exp_ne_zero w⟩

private theorem square_mem_slitPlane {z : ℂ} (hz : z ∈ oneDisk 1) : z ^ 2 ∈ slitPlane := by
  have hp := re_pos_of_mem_oneDisk hz
  have hz₀ : z ≠ 0 := fun he => by simp [he] at hp
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  let w : ℂ := (2 : ℂ) * log z
  have hw : w.im = 2 * arg z := by simp [w, mul_im, log_im]
  have he : exp w = z ^ 2 := by
    change exp ((2 : ℂ) * log z) = _
    rw [show (2 : ℂ) = (2 : ℕ) by norm_num, exp_nat_mul, exp_log hz₀]
  rw [← he]
  exact exp_mem_slitPlane_of_im (by rw [hw]; linarith [ha.1]) (by rw [hw]; linarith [ha.2])

/-- The degree-two threshold is attainable by a final pure exponential.
Take the principal log of the checked square and append the exponential fragment. -/
theorem exists_square_final_exp :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite)
      (hg : C.dag.node C.output = .gate () 2),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => z ^ 2) ∧
      ∀ z ∈ oneDisk 1, C.value scalarOne (C.dag.operand C.output (C.port C.output hg 1)) z = 1 := by
  obtain ⟨a, b, hb⟩ := exists_diskPower_upper 1 (by norm_num) (by linarith [Real.two_le_pi])
  obtain ⟨V, finite, C, hC, _⟩ := hb 1
  let T := C.normalize
  let D := T.realize
  let o : EMLIndex C.dag.storedGateCount := .inl 1
  have ho (z : ℂ) : D.evalAt scalarOne o z = some 1 :=
    D.evalAt_scalar (show D.dag.node o = .scalar () from rfl)
  have hD (z : ℂ) (hz : z ∈ oneDisk 1) : D.evalAt scalarOne D.output z = some (z ^ 2) :=
    (T.realize_eval z).trans ((C.normalize_eval hC.1 z).trans (by simpa using hC.2 z hz))
  let L := logFragment D.output o
  have hL := log_represents D scalarOne (oneDisk 1) D.output o (fun z => z ^ 2)
    (fun z hz => ⟨hD z hz, square_mem_slitPlane hz⟩) (fun z _ => ho z)
  let E := exponentialFragment (V := EMLIndex C.dag.storedGateCount ⊕ Fin 3) (.inr 2) (.inl o)
  let P := E.extend (L.extend D)
  have hg : P.dag.node P.output = .gate () 2 := rfl
  have hout : P.Represents scalarOne (oneDisk 1) (fun z => z ^ 2) := by
    intro z hz
    have he := exponential_represents (L.extend D) scalarOne (oneDisk 1) (.inr 2) (.inl o)
      (fun z => log (z ^ 2)) hL (fun z _ => (L.evalAt_old D scalarOne z o).trans (ho z)) z hz
    change P.eval scalarOne z = some (exp (log (z ^ 2))) at he
    rwa [exp_log (slitPlane_ne_zero (square_mem_slitPlane hz))] at he
  refine ⟨_, inferInstance, P, hg, ⟨fun _ => rfl, hout⟩, fun z _ => ?_⟩
  exact P.value_scalar (show P.dag.node (.inl (.inl o)) = .scalar () from rfl)

/-- Analytic growth and the slit-plane condition alone permit arbitrarily
high nonzero cancellation order. The pair here is analytic data without a
stored-syntax cost hypothesis. -/
theorem slit_growth_allows_scaled_power (m : ℕ) :
    ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (oneDisk 1) ∧ MapsTo V (oneDisk 1) slitPlane ∧
      (∀ x : ℝ, (V x).im = 0) ∧ ∀ z ∈ oneDisk 1, exp 0 - log (V z) = (z / 2) ^ m := by
  let W (z : ℂ) := 1 - (z / 2) ^ m
  have hstrip (z : ℂ) (hz : z ∈ oneDisk 1) : |(W z).im| ≤ 1 := by
    have h := show ‖z - 1‖ < 1 from hz
    have hn : ‖z‖ < 2 := by
      calc
        ‖z‖ = ‖z - 1 + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ < 2 := by rw [norm_one]; linarith
    have hq : ‖z / (2 : ℂ)‖ ≤ 1 := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    simp only [W, sub_im, one_im, zero_sub, abs_neg]
    exact (abs_im_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq)
  have hbounds (z : ℂ) (hz : z ∈ oneDisk 1) : -Real.pi < (W z).im ∧ (W z).im < Real.pi := by
    have hw := abs_le.mp (hstrip z hz)
    constructor <;> linarith [hw.1, hw.2, Real.two_le_pi]
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (oneDisk 1) := differentiableOn_const 1
  have hid : DifferentiableOn ℂ (fun z : ℂ => z) (oneDisk 1) := differentiableOn_id
  refine ⟨fun z => exp (W z), (hc.sub ((hid.div_const 2).pow m)).cexp,
    fun z hz => exp_mem_slitPlane_of_im (hbounds z hz).1 (hbounds z hz).2, ?_, ?_⟩
  · intro x
    change (exp (1 - ((x : ℂ) / 2) ^ m)).im = 0
    rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_exp, ofReal_im]
  · intro z hz
    change exp 0 - log (exp (W z)) = _
    rw [exp_zero, log_exp (hbounds z hz).1 (hbounds z hz).2.le]
    exact sub_sub_cancel _ _

/-- The inverse square stays off the principal cut throughout the radius-one disk. -/
theorem inverse_square_mem_slitPlane {z : ℂ} (hz : z ∈ oneDisk 1) :
    (z ^ 2)⁻¹ ∈ slitPlane := by
  have hpos := re_pos_of_mem_oneDisk hz
  have hz₀ : z ≠ 0 := fun he => by simp [he] at hpos
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
  let w : ℂ := -((2 : ℂ) * log z)
  have hw : w.im = -2 * arg z := by
    simp [w, mul_im, log_im]
  have hlow : -Real.pi < w.im := by rw [hw]; linarith [ha.2]
  have hupp : w.im < Real.pi := by rw [hw]; linarith [ha.1]
  have he : exp w = (z ^ 2)⁻¹ := by
    simp only [w, exp_neg]
    rw [show (2 : ℂ) = (2 : ℕ) by norm_num, exp_nat_mul, exp_log hz₀]
  rw [← he]
  exact exp_mem_slitPlane_of_im hlow hupp

/-- The inverse square from the checked construction is a principal-safe right operand
with exact inverse-quadratic growth on the positive real radius. -/
theorem exists_inverse_square_boundary_control :
    ∃ (V : Type) (finite : Fintype V) (C : @EMLCircuit V Unit finite),
      C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => (z ^ 2)⁻¹) ∧
      MapsTo (fun z : ℂ => (z ^ 2)⁻¹) (oneDisk 1) slitPlane ∧
      ∀ x : ℝ, 0 < x → x < 1 → ((C.value scalarOne C.output x).re * x ^ 2 = 1) := by
  obtain ⟨V, finite, C, hC, _⟩ := exists_diskInversePower_log_upper 1
  change C.RepresentsConstantOne scalarOne (oneDisk 1) (fun z => (z ^ 2)⁻¹) at hC
  refine ⟨V, finite, C, hC, fun _ hz => inverse_square_mem_slitPlane hz, ?_⟩
  intro x hx hx₁
  have hz := ofReal_mem_oneDisk hx (by linarith : x < 2)
  have h := Option.some.inj ((C.eval_eq_some_of_safe (hC.2.definedOn C _ hz)).symm.trans (hC.2 _ hz))
  change C.value scalarOne C.output x = ((x : ℂ) ^ 2)⁻¹ at h
  rw [h, ← ofReal_pow, ← ofReal_inv, ofReal_re, inv_mul_cancel₀ (pow_ne_zero _ hx.ne')]

end Incidence.EMLCircuit
