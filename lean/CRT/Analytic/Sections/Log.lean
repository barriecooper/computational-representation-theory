module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace Incidence
open Set Complex
open scoped ENat Topology

/-- A coordinate section of the exponential span over a subset of the punctured
plane. The logarithm is existential and is allowed to use any holomorphic branch. -/
def HasLogSection (U : Set ℂ) : Prop :=
  ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ EqOn (exp ∘ l) id U

theorem local_log_section {z : ℂ} (hz : z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ {0}ᶜ ∧ HasLogSection U := by
  let U := (fun w : ℂ => w / z) ⁻¹' slitPlane
  have ho : IsOpen U := isOpen_slitPlane.preimage (continuous_id.div_const z)
  refine ⟨U, ho, ?_, ?_, ?_⟩
  · change z / z ∈ slitPlane
    simp [div_self hz, one_mem_slitPlane]
  · intro w hw
    have h := slitPlane_ne_zero hw
    exact fun hzero => h (by simp [show w = 0 from hzero])
  · refine ⟨fun w => log z + log (w / z), ?_, ?_⟩
    · intro w hw
      exact ((analyticAt_const.add ((analyticAt_id.div_const (c := z)).clog hw)).differentiableAt).differentiableWithinAt
    · intro w hw
      change exp (log z + log (w / z)) = w
      rw [exp_add, exp_log hz, exp_log (slitPlane_ne_zero hw)]
      field_simp

abbrev punctured : Set ℂ := {0}ᶜ

theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

theorem punctured_one : (1 : ℂ) ∈ punctured := one_ne_zero

/-- Differentiate a relational logarithm, using only its equation on the open. -/
theorem log_mul_deriv {U : Set ℂ} {l g : ℂ → ℂ} {x b : ℂ}
    (ho : IsOpen U) (hx : x ∈ U) (hl : DifferentiableAt ℂ l x)
    (he : EqOn (exp ∘ l) g U) (hg : HasDerivAt g b x) :
    g x * deriv l x = b := by
  have h := (Complex.hasDerivAt_exp (l x)).comp x hl.hasDerivAt
  have he' : exp ∘ l =ᶠ[𝓝 x] g := Filter.mem_of_superset (ho.mem_nhds hx) he
  have hh : exp (l x) = g x := he hx
  simpa only [hh] using (h.congr_of_eventuallyEq he'.symm).unique hg

/-- On a punctured open, a logarithm of a monomial has logarithmic derivative
given by the monomial exponent. -/
theorem log_monomial_deriv {U : Set ℂ} {c z : ℂ} {k : ℕ} {l : ℂ → ℂ}
    (ho : IsOpen U) (hz : z ∈ U) (hnz : z ≠ 0)
    (hl : DifferentiableAt ℂ l z) (he : EqOn (exp ∘ l) (fun x => c * x ^ k) U) :
    HasDerivAt l ((k : ℂ) / z) z := by
  have hc : c ≠ 0 := by
    intro hc
    have hh : exp (l z) = c * z ^ k := he hz
    simp [hc, exp_ne_zero] at hh
  have hm := log_mul_deriv ho hz hl he ((hasDerivAt_pow k z).const_mul c)
  have hd : deriv l z = (k : ℂ) / z := by
    apply (eq_div_iff hnz).2
    have ha := congrArg (fun y : ℂ => y * z) hm
    have hp : (↑k : ℂ) * z ^ (k - 1) * z = ↑k * z ^ k := by
      cases k with
      | zero => simp
      | succ k => simp [pow_succ, mul_assoc]
    rw [show c * z ^ k * deriv l z * z = c * z ^ k * (deriv l z * z) by ring,
      mul_assoc c (↑k * z ^ (k - 1)) z, hp] at ha
    apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero k hnz))
    calc
      c * z ^ k * (deriv l z * z) = c * (↑k * z ^ k) := ha
      _ = c * z ^ k * ↑k := by ring
  simpa only [hd] using hl.hasDerivAt

end Incidence
