module

public import CRT.Analytic.EML.Principal
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Ring

/-! # Triangular substitution on convergent one-variable jets -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection
open Filter
open scoped Topology

/-- Successive removable divided differences give ordinary Taylor coefficients. -/
def coeff (f : ℂ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | n+1 => coeff (dslope f 0) n

variable {f g h q : ℂ → ℂ}

/-- The finite jet only uses the germ. -/
theorem germ (e : f =ᶠ[𝓝 0] g) (n : ℕ) : coeff f n = coeff g n := by
  induction n generalizing f g with
  | zero => exact e.eq_of_nhds
  | succ n ih =>
    apply ih
    filter_upwards [e] with t ht
    by_cases ht0 : t = 0
    · simp [ht0,dslope_same,e.deriv_eq]
    rw [dslope_of_ne _ ht0,dslope_of_ne _ ht0,slope_def_field,slope_def_field,
      ht,e.eq_of_nhds]

private theorem splitAt (f : ℂ → ℂ) (x y : ℂ) :
    (y-x) * dslope f x y = f y - f x := sub_smul_dslope f x y

/-- Peel a power of the parameter. Continuity fixes the value at the puncture. -/
theorem strip (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hq : AnalyticAt ℂ q 0) (n : ℕ) (e : ∀ t, g t - h t = t^(n+1) * q t) :
    ∀ t, dslope g 0 t - dslope h 0 t = t^n * q t := by
  have base : g 0 - h 0 = 0 := by simp [e]
  have ne (t : ℂ) (ht : t ≠ 0) : dslope g 0 t - dslope h 0 t = t^n * q t := by
    apply mul_left_cancel₀ ht
    have a := splitAt g 0 t
    have b := splitAt h 0 t
    rw [sub_zero] at a b
    rw [mul_sub,a,b,sub_sub_sub_comm,e,base,sub_zero,pow_succ]
    ring
  intro t
  by_cases ht : t = 0
  · subst t
    have u := ((hg.dslope 0).sub (hh.dslope 0)).continuousAt
    have v : ContinuousAt (fun t => t^n * q t) 0 :=
      (continuousAt_id.pow n).mul hq.continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      (u.continuousWithinAt (s := {0}ᶜ)) (v.continuousWithinAt (s := {0}ᶜ))
      (eventually_mem_nhdsWithin.mono ne)
  exact ne t ht

theorem extract (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hq : AnalyticAt ℂ q 0) (n : ℕ) (e : ∀ t, g t - h t = t^n * q t)
    (k : ℕ) (hk : k ≤ n) :
    coeff g k - coeff h k = if k = n then q 0 else 0 := by
  induction n generalizing g h k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa [coeff] using e 0
  | succ n ih =>
    cases k with
    | zero => simp [coeff,e]
    | succ k =>
      simpa [coeff] using ih (hg.dslope 0) (hh.dslope 0) (strip hg hh hq n e) k
        (Nat.le_of_succ_le_succ hk)

/-- Expand around the fixed base. One divided difference of the outer
function costs one order, supplied by the old arc minus its base value. -/
theorem substitute (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hf : AnalyticAt ℂ f (h 0)) (hq : AnalyticAt ℂ q 0)
    (n : ℕ) (e : ∀ t, g t - h t = t^n * q t) (same : g 0 = h 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = deriv f (h 0) * q 0 ∧
      ∀ t, f (g t) - f (h t) = t^n * r t := by
  induction n generalizing f q with
  | zero =>
    refine ⟨fun t => f (g t) - f (h t), (hf.comp_of_eq hg same).sub (hf.comp hh), ?_, by simp⟩
    have z := e 0
    simp [same] at z
    simp [same,← z]
  | succ n ih =>
    let s := dslope f (h 0)
    have hs : AnalyticAt ℂ s (h 0) := hf.dslope _
    obtain ⟨r,hr,r0,er⟩ := ih hs (show AnalyticAt ℂ (fun t => t * q t) 0 from
      analyticAt_id.mul hq) (fun t => by rw [e,pow_succ,mul_assoc])
    refine ⟨fun t => q t * s (g t) + dslope h 0 t * r t,
      (hq.mul (hs.comp_of_eq hg same)).add ((hh.dslope 0).mul hr), ?_, ?_⟩
    · simp [r0,s,same,dslope_same,mul_comm]
    intro t
    have b := splitAt h 0 t
    rw [sub_zero] at b
    calc
      _ = (g t - h t) * s (g t) + (h t - h 0) * (s (g t) - s (h t)) := by
        have a : (g t-h 0) * s (g t) = _ := splitAt f (h 0) (g t)
        have c : (h t-h 0) * s (h t) = _ := splitAt f (h 0) (h t)
        rw [← sub_sub_sub_cancel_right (f (g t)) (f (h t)) (f (h 0)),← a,← c]
        ring
      _ = _ := by rw [e,er,← b,pow_succ]; ring

/-- Every analytic perturbation with the same lower jet factors in this way. -/
theorem factor (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (n : ℕ)
    (low : ∀ k < n, coeff g k = coeff h k) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ ∀ t, g t - h t = t^n * q t := by
  induction n generalizing g h with
  | zero => exact ⟨_,hg.sub hh,fun t => by simp⟩
  | succ n ih =>
    obtain ⟨q,hq,e⟩ := ih (hg.dslope 0) (hh.dslope 0)
      (fun k hk => low (k+1) (Nat.succ_lt_succ hk))
    refine ⟨q,hq,fun t => ?_⟩
    have a := splitAt g 0 t
    have b := splitAt h 0 t
    have base : g 0 = h 0 := low 0 (Nat.succ_pos _)
    rw [base,sub_zero] at a
    rw [sub_zero] at b
    rw [pow_succ',mul_assoc,← e,mul_sub,a,b,sub_sub_sub_cancel_right]

/-- Complete truncation comparison. The highest increment depends on the
base point and the new input coefficient alone. -/
theorem triangular (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hf : AnalyticAt ℂ f (h 0)) {n : ℕ} (hn : 0 < n)
    (low : ∀ k < n, coeff g k = coeff h k) (k : ℕ) (hk : k ≤ n) :
    coeff (f ∘ g) k - coeff (f ∘ h) k =
      if k = n then deriv f (h 0) * (coeff g n - coeff h n) else 0 := by
  obtain ⟨q,hq,e⟩ := factor hg hh n low
  have same : g 0 = h 0 := low 0 hn
  obtain ⟨r,hr,hr0,er⟩ := substitute hg hh hf hq n e same
  rw [extract (hf.comp_of_eq hg same) (hf.comp hh) hr n er k hk,hr0,
    extract hg hh hq n e n le_rfl,ite_eq_left rfl]

def shift (h : ℂ → ℂ) (n : ℕ) (u t : ℂ) := h t + t^n * u

theorem shift_analytic (hh : AnalyticAt ℂ h 0) (n : ℕ) (u : ℂ) :
    AnalyticAt ℂ (shift h n u) 0 :=
  hh.add ((analyticAt_id.pow n).mul analyticAt_const)

theorem shift_coeff (hh : AnalyticAt ℂ h 0) (n : ℕ) (u : ℂ) (k : ℕ) (hk : k ≤ n) :
    coeff (shift h n u) k - coeff h k = if k = n then u else 0 :=
  extract (shift_analytic hh n u) hh (q := fun _ => u) analyticAt_const n
    (by simp [shift]) k hk

end Incidence.GermCorrection
