module

public import CRT.Analytic.Sections
public import CRT.Analytic.Sections.Log
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Incidence
open Set Complex
open scoped ENat Topology

/-- A full centered circle obstructs a relational logarithm of a positive
power, even when the rest of the punctured plane is absent. -/
theorem log_monomial_exponent_zero_of_circle {U : Set ℂ} (ho : IsOpen U) {R : ℝ}
    (hR : 0 < R) (hcircle : ∀ t, circleMap 0 R t ∈ U)
    {c : ℂ} {k : ℕ} {l : ℂ → ℂ} (hl : DifferentiableOn ℂ l U)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k) U) : k = 0 := by
  by_contra hk
  have hpath (t : ℝ) : HasDerivAt (l ∘ circleMap 0 R) ((k : ℂ) * I) t := by
    have hn : circleMap 0 R t ≠ 0 := by
      intro h
      have hn := norm_circleMap_zero R t
      rw [h, norm_zero, abs_of_pos hR] at hn
      exact hR.ne' hn.symm
    have hU := hcircle t
    have hd := log_monomial_deriv ho hU hn
      ((hl _ hU).differentiableAt (ho.mem_nhds hU)) he
    have h := hd.scomp t (hasDerivAt_circleMap 0 R t)
    convert h using 1
    simp only [smul_eq_mul]
    field_simp
  have hperiod : circleMap 0 R (2 * Real.pi) = circleMap 0 R 0 := by
    simp [circleMap_zero, Complex.exp_mul_I]
  have hi : IntervalIntegrable (fun _ : ℝ => (k : ℂ) * I) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpath t) hi
  rw [intervalIntegral.integral_const] at h
  have hzero : ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * I) = 0 := by
    simpa [Function.comp_apply, hperiod, Algebra.smul_def] using h
  exact (mul_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne')
    (mul_ne_zero (by exact_mod_cast hk) I_ne_zero)) hzero

/-- A nonzero winding monomial admits no holomorphic logarithm on the punctured plane. -/
theorem log_monomial_exponent_zero {c : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l punctured)
    (he : EqOn (exp ∘ l) (fun x => c * x ^ k) punctured) : k = 0 := by
  apply log_monomial_exponent_zero_of_circle punctured_open (R := 1) zero_lt_one _ hl he
  intro t
  change circleMap 0 1 t ≠ 0
  intro h
  have hn := norm_circleMap_zero 1 t
  rw [h, norm_zero, abs_one] at hn
  norm_num at hn

theorem no_global_log_section : ¬ HasLogSection ({0}ᶜ : Set ℂ) := by
  rintro ⟨l, hl, he⟩
  have hk := log_monomial_exponent_zero (c := 1) (k := 1) hl (fun x hx => by simpa using he hx)
  omega

theorem no_compatible_log_cover {ι : Type*} (D : ι → Set ℂ) (s : ι → ℂ → ℂ)
    (ho : ∀ i, IsOpen (D i)) (hs : ∀ i, IsHolomorphicSection exp (D i) (s i))
    (cover : (⋃ i, D i) = ({0}ᶜ : Set ℂ)) :
    ¬ ∀ i j, EqOn (s i) (s j) (D i ∩ D j) := by
  intro h
  obtain ⟨t, ht, _⟩ := glue_holomorphic_sections D s ho hs h
  rw [cover] at ht
  exact no_global_log_section ⟨t, ht⟩

theorem puncturedPlane_connected : IsConnected ({0}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0

end Incidence
