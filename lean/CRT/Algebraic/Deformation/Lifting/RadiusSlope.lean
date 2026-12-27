module

public import CRT.Algebraic.Deformation.Lifting.GridRisk
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Turning point of the wrapped error
The derivative changes sign once, including a boundary turning point
at zero in dimension two. Comparisons use only polynomials.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
variable {n : ℕ} {H δ x y a : ℝ}

/-- Error at the last coordinate still subject to wrap. -/
def wrap (n : ℕ) (H δ x : ℝ) := H*x^n + δ/x^(n-2)

/-- Numerator of the derivative after clearing a positive denominator. -/
def turn (n : ℕ) (H δ x : ℝ) := n*H*x^(n+(n-2)) - ((n-2:ℕ):ℝ)*δ

private theorem derivative (n : ℕ) (H δ : ℝ) (hx : 0 < x) :
    HasDerivAt (wrap n H δ) (turn n H δ x / x^(n-2+1)) x := by
  have d (m : ℕ) : HasDerivAt (fun y : ℝ => y^m) ((m:ℝ) * x^m / x) x := by
    convert (hasDerivAt_id' x).fun_pow m using 1
    cases m with
    | zero => simp
    | succ m => rw [pow_succ];simp;field_simp
  have t := ((d n).const_mul H).add ((hasDerivAt_const x δ).div (d (n-2)) (by
    change x^(n-2) ≠ 0;positivity))
  convert t using 1
  rfl
  simp only [turn,pow_add,pow_one]
  field_simp
  ring

private theorem secant (n : ℕ) (H δ : ℝ) (hx : 0 < x) (l : x < y) :
    ∃ t ∈ Set.Ioo x y, turn n H δ t / t^(n-2+1) =
      (wrap n H δ y - wrap n H δ x) / (y-x) :=
  exists_hasDerivAt_eq_slope _ _ l
    (fun _ h => (derivative n H δ (hx.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => derivative n H δ (hx.trans h.1))

/-- Order test for the stationary radius. -/
theorem turn_lt (hn : 2 ≤ n) (hp : 0 < H) (δ : ℝ) (hx : 0 ≤ x) (xy : x < y) :
    turn n H δ x < turn n H δ y := by
  unfold turn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [sub_lt_sub_iff_right]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ xy hx (by omega)) (mul_pos np hp)

/-- The wrapped branch strictly decreases up to the stationary radius. -/
theorem before (hn : 2 ≤ n) (hp : 0 < H) (z : turn n H δ a = 0)
    (hx : 0 < x) (xy : x < y) (ya : y ≤ a) : wrap n H δ y < wrap n H δ x := by
  obtain ⟨t,m,e⟩ := secant n H δ hx xy
  have ht := hx.trans m.1
  have s := turn_lt hn hp δ ht.le (m.2.trans_le ya)
  rw [z] at s
  have h := div_neg_of_neg_of_pos s (show 0 < t^(n-2+1) by positivity)
  rw [e,div_lt_iff₀ (sub_pos.mpr xy),zero_mul] at h
  exact sub_neg.mp h

/-- The wrapped branch strictly increases after the stationary radius. -/
theorem after (hn : 2 ≤ n) (hp : 0 < H) (ha : 0 ≤ a) (z : turn n H δ a = 0)
    (hx : 0 < x) (xy : x < y) (ax : a ≤ x) : wrap n H δ x < wrap n H δ y := by
  obtain ⟨t,m,e⟩ := secant n H δ hx xy
  have ht := hx.trans m.1
  have s := turn_lt hn hp δ ha (ax.trans_lt m.1)
  rw [z] at s
  have h := div_pos s (show 0 < t^(n-2+1) by positivity)
  rw [e,div_pos_iff_of_pos_right (sub_pos.mpr xy)] at h
  exact sub_pos.mp h

/-- Positive real root by fractional power, also valid at zero. -/
theorem rootExists {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u^m = t := by
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨t ^ (1/(m:ℝ)),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast ht,div_mul_cancel₀ _ p.ne',Real.rpow_one]

/-- A nonnegative stationary threshold, possibly outside the unit interval. -/
theorem turning (hn : 2 ≤ n) (hp : 0 < H) (hd : 0 ≤ δ) :
    ∃ a, 0 ≤ a ∧ turn n H δ a = 0 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨u,m,e⟩ := rootExists (show 0 < n+(n-2) by omega)
    (show 0 ≤ ((n-2:ℕ):ℝ)*δ / (n*H) by positivity)
  refine ⟨u,m,?_⟩
  rw [turn,e,mul_div_cancel₀ _ (mul_pos np hp).ne',sub_self]

end Incidence.BilinearTensor.Noisy
