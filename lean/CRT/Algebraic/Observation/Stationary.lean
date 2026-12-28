module

public import CRT.Algebraic.Observation.SignedCounts

/-!
# Isolating stationary prices

A scalar polynomial sign change locates a feasible match. The match
supplies a lower bound on either side of the specified count split.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk
open Capped

/-- Denominator after eliminating the vertex depth. -/
def denom (ρ v : ℝ) := ρ*v^3+4*v-4

/-- Cleared energy residual at ratio ρ = m/(2k). -/
def residual (A k m N ρ v : ℝ) :=
  N*denom ρ v^2 - (k*(ρ*v)^2+m)*(A*(1+ρ*v)*v^2-A*denom ρ v)^2

/-- The matching residuals are qz and −z. -/
structure Stationary (A k m N v s z q : ℝ) : Prop where
  /-- Normal equation. -/
  normal : 2*k*q = m*v
  /-- Negative minimum value. -/
  depth : z = s*v^2-A
  /-- Right endpoint value. -/
  endpoint : A+4*s*(1-v) = q*z
  /-- Joint saturation. -/
  energy : (k*q^2+m)*z^2 = N

/-- Rational bracket test for a match. No root finder is trusted. -/
theorem isolate {A k m N ρ a b L U : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ ρ) (hA : 0 ≤ A)
    (ratio : 2*k*ρ = m) (dp : 0 < denom ρ a)
    (left : residual A k m N ρ a ≤ 0) (right : 0 ≤ residual A k m N ρ b)
    (hl : 0 ≤ L) (hu : 0 ≤ U)
    (low : L*denom ρ b ≤ A*(1+ρ*a)) (up : A*(1+ρ*b) ≤ U*denom ρ a) :
    ∃ v s z, v ∈ Set.Icc a b ∧ s ∈ Set.Icc L U ∧ Stationary A k m N v s z (ρ*v) := by
  obtain ⟨v,⟨x,y⟩,e⟩ := intermediate_value_Icc (f := residual A k m N ρ)
    hab (by unfold residual denom; fun_prop) (show (0:ℝ) ∈ _ from ⟨left,right⟩)
  have hv := ha.trans x
  have dl : denom ρ a ≤ denom ρ v := by unfold denom; gcongr
  have du : denom ρ v ≤ denom ρ b := by unfold denom; gcongr
  have d := dp.trans_le dl
  let s := A*(1+ρ*v)/denom ρ v
  refine ⟨v,s,s*v^2-A,⟨x,y⟩,⟨?_,?_⟩,?_,rfl,?_,?_⟩
  · apply (le_div_iff₀ d).mpr
    exact (mul_le_mul_of_nonneg_left du hl).trans (low.trans (by gcongr))
  · apply (div_le_iff₀ d).mpr
    exact le_trans (by gcongr : A*(1+ρ*v) ≤ A*(1+ρ*b)) (up.trans (by gcongr))
  · rw [← ratio]; ring
  · unfold s
    field_simp
    unfold denom
    ring
  · unfold s
    unfold residual at e
    field_simp
    linarith

/-- A match controls the whole side of a count split on which the
envelope energy decreases. Supply the two threshold checks explicitly. -/
theorem Stationary.lower {I : Type} [Fintype I] {Q : I → Query}
    {A L S B N v s z q k m τ r : ℝ} {D : (I → ℂ) → ℂ} {i p j w : ℕ}
    (h : Stationary A k m N v s z q) (hs : splits Q τ i p j w)
    (ha : 0 ≤ A) (hl : |-(2*s*v)| ≤ L) (hc : 0 < s) (hu : s ≤ S)
    (hb : 0 ≤ B) (hv : v ≤ τ) (hz : A ≤ z) (hx : 0 ≤ q*z)
    (left : -q*z ≤ s*(τ-v)^2-z) (right : s*(τ-v)^2-z ≤ z)
    (total : (i:ℝ)+j = k+m) (side : ((i:ℝ)-k)*(q^2-1) ≤ 0)
    (hd : Guarantees Q A L S B N D r) : s ≤ r := by
  have env : ∀ y : ℝ, 0 ≤ y → y ≤ 2 →
      |A+ -(2*s*v)*y+s*y^2| ≤ if τ ≤ y then q*z else z := by
    apply quadratic hc _ _ _ hz
    · linarith [h.depth]
    · linarith [congrArg (fun x : ℝ => 4*s*x) h.depth]
    · linarith [mul_nonneg hc.le (sub_nonneg.mpr hv)]
    · linarith [h.depth]
    · linarith [h.endpoint]
  apply certificate (a := A) (b := 0) (X := q*z) (Y := q*z) (Z := z) (W := z)
    hs (abs_of_nonneg ha).le hl (by rwa [abs_of_pos hc]) (by simpa)
    (by simpa using env) (by simpa using env) (by simp [hx,ha.trans hz]) _ hd
  rw [← h.energy,show (j:ℝ) = k+m-i by linarith]
  linarith [mul_nonpos_of_nonpos_of_nonneg side (sq_nonneg z)]

/-- Match a signed row to the lower certificate. A remaining response e
to curvature costs exactly the extra term in this upper bound. -/
theorem Stationary.upper {I : Type} [Fintype I] {Q : I → Query}
    {A L S B N v s z q k m d e : ℝ} {D : (I → ℂ) → ℂ}
    (h : Stationary A k m N v s z q) (w : I → ℝ)
    (den : d = m*v*(2-v)) (dp : 0 < d) (hp : 0 ≤ k) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (sign : k*q ≤ m)
    (id : ∀ (a l c b : ℂ) (u : I → ℂ),
      D (fun i => signal (Q i) a l c b + u i) - c =
        ((k*q-m)/d:ℝ)*a + (e:ℂ)*b + ∑ i, (w i : ℂ)*u i)
    (cost : ∑ i, |w i|^2 = (k*q^2+m)/d^2) :
    Guarantees Q A L S B N D (s + |e| * B) := by
  let R := (k*q^2+m)*z/d
  have price : |(k*q-m)/d| * A + R = s := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr sign) dp.le)]
    unfold R
    field_simp
    rw [den]
    linear_combination -k*q*h.endpoint + m*h.depth + (2*s*(1-v))*h.normal
  intro a l c b ha _ _ hb u hu
  rw [id,← price,add_right_comm _ R]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |w i|) (fun i => ‖u i‖)
  apply le_of_sq_le_sq (t.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans _))
    (show 0 ≤ R by unfold R; positivity)
  rw [cost,← h.energy]
  unfold R
  exact le_of_eq (by ring)

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk
