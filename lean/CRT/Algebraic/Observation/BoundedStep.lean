module

public import CRT.Algebraic.Observation.FinitePath

/-!
# Two raw readings with no affine drift

Normalize the step horizon to one. Write the squared joint noise budget
as 32 R² so the endpoint decoder has noise price R. The displacement cap
applies along the whole signed interval, including unsampled parameters.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.Capped
open MELMultivariateArithmetic MELMultivariateFiltration ProjectiveProductPrograms

/-- Displacement of the product slot. Its negative moves the compensator. -/
def pulse (c b : ℂ) (t : ℝ) : ℂ := c*t + b*(t:ℂ)^2

/-- One shared slope and curvature, with simultaneous coefficient and slot caps. -/
def Allowed (S B M : ℝ) (c b : ℂ) : Prop :=
  ‖c‖ ≤ S ∧ ‖b‖ ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → ‖pulse c b t‖ ≤ M

/-- A charged location, with real signed step and vertical coordinate. -/
structure Query where
  t : ℝ
  y : ℝ
  nz : t ≠ 0
  step : |t| ≤ 1
  lo : 0 ≤ y
  hi : y ≤ 2

/-- The noiseless reading before any differencing. -/
def raw (i : Query) (c b : ℂ) := pulse c b i.t * (i.y:ℂ)^2

/-- A single based network gives the specified readings simultaneously. -/
theorem realization (c b : ℂ) :
    ∃ f : PolynomialFamily 2 2 (Fin 2), f.BasedAt (binaryWitness true) ∧
      ∀ i : Query, read f i.t i.y = raw i c b := by
  obtain ⟨f,h,e⟩ := mixed 0 0 c b 0
  exact ⟨f,h,fun i => by simp [e,raw,pulse]⟩

/-- The rule gets two corrupted raw values, with a single sum-of-squares bound. -/
def Safe (i j : Query) (S B M R : ℝ) (D : ℂ → ℂ → ℂ) (r : ℝ) :=
  ∀ c b : ℂ, Allowed S B M c b → ∀ u v : ℂ, ‖u‖^2 + ‖v‖^2 ≤ 32*R^2 →
    ‖D (raw i c b + u) (raw j c b + v) - c‖ ≤ r

/-- Both signs of a pure slope respect the cap as soon as its modulus does. -/
theorem pureSlope {S B M : ℝ} {c : ℂ} (hs : ‖c‖ ≤ S) (hb : 0 ≤ B) (hm : ‖c‖ ≤ M) :
    Allowed S B M c 0 := by
  refine ⟨hs,by simpa using hb,fun t ht => ?_⟩
  simp only [pulse,zero_mul,add_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans hm

/-- Maximal absolute response to a pure slope anywhere on the allowed rectangle. -/
theorem ceiling (i : Query) (c : ℂ) : ‖raw i c 0‖ ≤ ‖c‖ * 4 := by
  simp only [raw,pulse,zero_mul,add_zero,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg i.lo]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) i.step)
    (by nlinarith [i.lo,i.hi]) (sq_nonneg _) (norm_nonneg _)

/-- Pair the two signs of a hidden pure slope against any rule at any locations. -/
theorem lower {i j : Query} {S B M R r : ℝ} {D : ℂ → ℂ → ℂ}
    (hs : 0 ≤ S) (hb : 0 ≤ B) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (h : Safe i j S B M R D r) : min (min S M) R ≤ r := by
  let s := min (min S M) R
  have sn : 0 ≤ s := le_min (le_min hs hm) hr
  have sr : s ≤ R := min_le_right _ _
  have ss : s ≤ S := (min_le_left _ _).trans (min_le_left _ _)
  have sm : s ≤ M := (min_le_left _ _).trans (min_le_right _ _)
  have test (c : ℂ) (hc : ‖c‖ = s) : ‖D 0 0 - c‖ ≤ r := by
    have bound (k : Query) : ‖raw k c 0‖^2 ≤ (R*4)^2 := by
      have a := ceiling k c
      rw [hc] at a
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have e := h c 0 (pureSlope (hc.le.trans ss) hb (hc.le.trans sm))
      (-raw i c 0) (-raw j c 0) (by rw [norm_neg,norm_neg]; nlinarith [bound i,bound j])
    simpa only [add_neg_cancel] using e
  have hn : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn]
  have a := test s hn
  have b := test (-s : ℂ) (by rw [norm_neg,hn])
  have t := norm_sub_le (D 0 0 - -(s:ℂ)) (D 0 0 - (s:ℂ))
  rw [show D 0 0 - -(s:ℂ) - (D 0 0 - (s:ℂ)) = 2*(s:ℂ) by ring,
    norm_mul,hn,show ‖(2:ℂ)‖ = 2 by simp] at t
  change s ≤ r
  linarith

/-- Positive endpoint of the maximal signed experiment. -/
def plus : Query := ⟨1,2,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Negative endpoint at the same spatial coordinate. -/
def minus : Query := ⟨-1,2,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Opposite raw readings cancel every even curvature term. -/
theorem signed (S B M : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    Safe plus minus S B M R (fun u v => (u-v)/8) R := by
  intro c b _ u v h
  have hu : ‖u‖ + ‖v‖ ≤ 8*R := by
    by_contra! ha
    have hp := mul_pos (sub_pos.mpr ha) (show 0 < ‖u‖ + ‖v‖ + 8*R by linarith)
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  change ‖(raw plus c b + u - (raw minus c b + v))/8 - c‖ ≤ R
  rw [show (raw plus c b + u - (raw minus c b + v))/8 - c = (u-v)/8 by
    norm_num [raw,plus,minus,pulse] <;> ring, norm_div,show ‖(8:ℂ)‖ = 8 by simp]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr (by linarith [norm_sub_le u v])

/-- Exact minimum across locations, signs and all two-reading decoders.
The zero decoder handles either active cap. -/
theorem optimum {S B M R : ℝ} (hs : 0 ≤ S) (hb : 0 ≤ B) (hm : 0 ≤ M) (hr : 0 ≤ R) :
    IsLeast {r | ∃ i j D, Safe i j S B M R D r} (min (min S M) R) := by
  constructor
  · refine ⟨plus,minus,?_⟩
    rcases le_total (min S M) R with h|h
    · rw [min_eq_left h]
      refine ⟨fun _ _ => 0,?_⟩
      intro c b hc _ _ _
      rw [zero_sub,norm_neg]
      have hp := hc.2.2 1 (by norm_num)
      have hn := hc.2.2 (-1) (by norm_num)
      have a := norm_sub_le (pulse c b 1) (pulse c b (-1))
      rw [show pulse c b 1 - pulse c b (-1) = 2*c by
        norm_num [pulse] <;> ring,
        norm_mul,show ‖(2:ℂ)‖ = 2 by simp] at a
      exact le_min hc.1 (by linarith)
    · rw [min_eq_right h]
      exact ⟨_,signed S B M hr⟩
  · rintro r ⟨i,j,D,h⟩
    exact lower hs hb hm hr h

end Incidence.ProductWitnessTangent.Experiment.Capped
