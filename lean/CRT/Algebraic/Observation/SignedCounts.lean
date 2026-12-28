module

public import CRT.Algebraic.Observation.IntegerRisk

/-!
# Sign-sensitive certificates for fixed designs

Partition the index type twice. Choose a single hidden curvature after
counting, then interpolate the two unit-step envelopes down to zero.
-/

@[expose] public section
noncomputable section
namespace Incidence.ProductWitnessTangent.Experiment.IntegerRisk
open Capped
variable {I : Type} [Fintype I]

/-- Counts for the two spatial classes, with positive counts inside each. -/
def splits (q : I → Query) (τ : ℝ) (k p m w : ℕ) : Prop :=
  let H := Finset.univ.filter fun i => τ ≤ (q i).y
  let J := Finset.univ.filter fun i => ¬τ ≤ (q i).y
  k = H.card ∧ p = (H.filter fun i => 0 ≤ (q i).t).card ∧
  m = J.card ∧ w = (J.filter fun i => 0 ≤ (q i).t).card

/-- Passing the same bounds twice specializes to ordinary counts.
The four prices here are squared amplitudes. -/
theorem signedCount {q : I → Query} {τ N U V W Y : ℝ} {k p m w : ℕ}
    (hs : splits q τ k p m w) (f : I → ℝ)
    (high : ∀ i, τ ≤ (q i).y → f i ^ 2 ≤ if 0 ≤ (q i).t then U else V)
    (low : ∀ i, ¬τ ≤ (q i).y → f i ^ 2 ≤ if 0 ≤ (q i).t then W else Y)
    (cost : p*U + (k-(p:ℝ))*V + (w*W + (m-(w:ℝ))*Y) ≤ N) :
    ∑ i, f i ^ 2 ≤ N := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hs
  have part (s : Finset I) (a b : ℝ)
      (h : ∀ i ∈ s, f i ^ 2 ≤ if 0 ≤ (q i).t then a else b) :
      ∑ i ∈ s, f i ^ 2 ≤ (s.filter fun i => 0 ≤ (q i).t).card*a +
        (s.card-((s.filter fun i => 0 ≤ (q i).t).card:ℝ))*b := by
    apply (Finset.sum_le_sum h).trans
    rw [show (∑ i ∈ s, if 0 ≤ (q i).t then a else b) =
        ∑ i ∈ s, ((if 0 ≤ (q i).t then a-b else 0) + b) by
          apply Finset.sum_congr rfl
          intro i _
          split <;> ring,
      Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => τ ≤ (q i).y)]
  exact (add_le_add (part _ U V fun i hi => high i (Finset.mem_filter.mp hi).2)
    (part _ W Y fun i hi => low i (Finset.mem_filter.mp hi).2)).trans cost

/-- Every realized pattern is among the finite tests. -/
theorem patterns (q : I → Query) (τ : ℝ) :
    ∃ k p m w, splits q τ k p m w ∧ k+m = Fintype.card I ∧ p ≤ k ∧ w ≤ m := by
  refine ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,?_,Finset.card_filter_le _ _,Finset.card_filter_le _ _⟩
  rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]

/-- Uniform bound at all magnitudes by interpolation. The unperturbed
polynomial may be as large as twice the signed envelope. -/
theorem interpolate {h x d u : ℝ} (lo : 0 ≤ h) (hi : h ≤ 1)
    (base : |x| ≤ 2*u) (tip : |x+d| ≤ u) : |h*(x+h*d)| ≤ u := by
  have hu := (abs_nonneg _).trans tip
  rw [show h*(x+h*d) = h*(1-h)*x+h^2*(x+d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (h^2),abs_of_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)),
    abs_of_nonneg (sq_nonneg h)]
  apply (add_le_add (mul_le_mul_of_nonneg_left base (mul_nonneg lo (sub_nonneg.mpr hi)))
    (mul_le_mul_of_nonneg_left tip (sq_nonneg h))).trans
  linarith [mul_nonneg hu (sq_nonneg (1-h))]

/-- Endpoint tests sufficient for the high and low absolute envelopes. -/
theorem quadratic {a l c τ X Z : ℝ} (hc : 0 < c)
    (rise : 0 ≤ l+2*c*τ) (left : -X ≤ a+l*τ+c*τ^2)
    (right : a+2*l+4*c ≤ X) (start : a ≤ Z) (stop : a+l*τ+c*τ^2 ≤ Z)
    (depth : l^2 ≤ 4*c*(a+Z)) (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 2) :
    |a+l*y+c*y^2| ≤ if τ ≤ y then X else Z := by
  split
  next h =>
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr h) rise,mul_nonneg hc.le (sq_nonneg (y-τ))]
    · have t : 0 ≤ l+c*(2+y) := by nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr hi) t]
  next h =>
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
      linarith [sq_nonneg (2*c*y+l)]
    · by_cases hy : l+c*τ ≤ 0
      · linarith [mul_nonpos_of_nonneg_of_nonpos lo hy,
          mul_nonneg (mul_nonneg hc.le lo) (sub_nonneg.mpr (le_of_not_ge h))]
      · linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (le_of_not_ge hy),
          mul_nonneg (mul_nonneg hc.le lo) (sub_nonneg.mpr (le_of_not_ge h))]

/-- Unit-step tests imply a raw amplitude bound for either sign. -/
theorem signedSignal (q : Query) (a l c b U V : ℝ)
    (pos : |a+l*q.y+(c+b)*q.y^2| ≤ U) (neg : |a+l*q.y+(c-b)*q.y^2| ≤ V)
    (small : |b| *4 ≤ U ∧ |b| *4 ≤ V) :
    ‖signal q a l c b‖^2 ≤ if 0 ≤ q.t then U^2 else V^2 := by
  rw [show signal q a l c b =
      ((q.t*(a+l*q.y+c*q.y^2+q.t*(b*q.y^2)):ℝ):ℂ) by simp [signal,raw,pulse]; ring,
    Complex.norm_real,Real.norm_eq_abs]
  have d : |b*q.y^2| ≤ |b| *4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg q.y)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [q.lo,q.hi]) (abs_nonneg _)
  let x := a+l*q.y+c*q.y^2
  have pp : |x+b*q.y^2| ≤ U := by unfold x; convert pos using 2; ring
  have nn : |x+ -(b*q.y^2)| ≤ V := by unfold x; convert neg using 2; ring
  split
  next h =>
    have e : |x| ≤ 2*U := by linarith [abs_sub_abs_le_abs_add x (b*q.y^2),small.1]
    have u := interpolate h ((le_abs_self _).trans q.step) e pp
    exact pow_le_pow_left₀ (abs_nonneg _) u 2
  next h =>
    have e : |x| ≤ 2*V := by
      have r := abs_sub_abs_le_abs_add x (-(b*q.y^2))
      rw [abs_neg] at r
      linarith [small.2]
    have u := interpolate (neg_nonneg.mpr (le_of_not_ge h)) ((neg_le_abs _).trans q.step) e nn
    rw [neg_mul_neg,neg_mul,abs_neg] at u
    exact pow_le_pow_left₀ (abs_nonneg _) u 2

/-- One feasible hidden tuple per pattern suffices against any decoder.
The caller can select the tuple after applying `patterns`. -/
theorem certificate {q : I → Query} {τ A L S B N r a l c b X Y Z W : ℝ}
    {k p m w : ℕ} {D : (I → ℂ) → ℂ}
    (hs : splits q τ k p m w) (ha : |a| ≤ A) (hl : |l| ≤ L) (hc : |c| ≤ S)
    (hb : |b| ≤ B)
    (pos : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → |a+l*y+(c+b)*y^2| ≤ if τ ≤ y then X else Z)
    (neg : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → |a+l*y+(c-b)*y^2| ≤ if τ ≤ y then Y else W)
    (small : |b| *4 ≤ X ∧ |b| *4 ≤ Y ∧ |b| *4 ≤ Z ∧ |b| *4 ≤ W)
    (cost : p*X^2 + (k-(p:ℝ))*Y^2 + (w*Z^2 + (m-(w:ℝ))*W^2) ≤ N)
    (hd : Guarantees q A L S B N D r) : c ≤ r := by
  apply hiddenRaw ha hl hc hb _ hd
  apply signedCount hs _ _ _ cost
  all_goals
    intro i h
    have u := pos _ (q i).lo (q i).hi
    have v := neg _ (q i).lo (q i).hi
    simp only [h,↓reduceIte] at u v
    exact signedSignal _ _ _ _ _ _ _ u v (by tauto)

end Incidence.ProductWitnessTangent.Experiment.IntegerRisk
