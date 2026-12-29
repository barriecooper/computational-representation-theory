module

public import CRT.Algebraic.Observation.SchattenPrice

/-!
# A spectral certificate beyond the frame window

The separate analytic input is weak log-majorization of the reversed
tail by the products of the two singular lists in like order. We keep
this as an explicit hypothesis here, discharged in `AllMoments`.
`priceOfLogBound` transfers it to all
positive exponents, including the trace price, without any triangle
inequality for a quasi-norm.
-/

@[expose] public section
noncomputable section
namespace Incidence.Pure
open Finset
variable {n h k : ℕ} {q : ℝ} {s : Fin n → ℝ}

/-- Weak log-majorization with a supplied sorting permutation. Only
positive entries of the smaller profile enter the prefix tests. -/
def LogBound (c z : Fin n → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin n), Antitone (c ∘ e) ∧
    (∀ i, 0 < c (e i) → 0 < z i) ∧
    ∀ u, (∑ i, if i ≤ u then Real.log (c (e i)) else 0) ≤
      ∑ i, if i ≤ u then (if 0 < c (e i) then Real.log (z i) else 0) else 0

private theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) :
    a^q + (Real.log b - Real.log a) * a^q * q ≤ b^q := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb]
  have j := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (Real.log b*q - Real.log a*q)) (Real.exp_pos (Real.log a*q)).le
  rw [← Real.exp_add,sub_add_cancel] at j
  linarith

/-- Each positive power sum is monotone under the prefix certificate.
The tangent inequality is applied to the exponential of the log, so
there is no convexity requirement on the power itself. -/
theorem LogBound.powers {c z : Fin n → ℝ} (h : LogBound c z)
    (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, 0 ≤ z i) (hq : 0 < q) :
    ∑ i, c i ^ q ≤ ∑ i, z i ^ q := by
  obtain ⟨e,m,p,l⟩ := h
  let x i := c (e i)
  let b i := if 0 < x i then Real.log (z i) else 0
  have u := liftPrefix (fun i => Real.log (x i)) b id id
    (s := fun i => x i ^ q) (fun i => Real.rpow_nonneg (hc _) q)
    (fun _ _ a => Real.rpow_le_rpow (hc _) (m a) hq.le) l
  have v : ∀ i, x i^q + (b i - Real.log (x i))*x i^q*q ≤ z i^q := by
    intro i
    by_cases hi : 0 < x i
    · simp only [b,ite_eq_left hi]
      exact tangent hi (p i hi) q
    have he : x i = 0 := le_antisymm (not_lt.mp hi) (hc _)
    simpa [he,Real.zero_rpow hq.ne'] using Real.rpow_nonneg (hz i) q
  rw [← Equiv.sum_comp e (fun i => c i ^ q)]
  change ∑ i, x i ^ q ≤ _
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => v i)
  simp only [sum_add_distrib,← sum_mul,sub_mul,sum_sub_distrib]
  rw [← sub_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr u) hq.le)

/-- Opposite tail padded with zeros on the unused prefix. -/
def tailProducts (h : ℕ) (s : Fin n → ℝ) (i : Fin n) :=
  if h ≤ i.val then s i * s (flipAt h i) else 0

/-- Sorted singular products in the same order, with multiplicities. -/
def likeProducts (A D : Sq n) (i : Fin n) :=
  (portMap A).singularValues i * (portMap D).singularValues i

/-- A single exponent-independent premise, applied only to actual
completions. The theorem pairedLog supplies it by a two-flag argument.
The balanced construction for the upper bound needs no premise. -/
theorem priceOfLogBound (p : ∀ i, 0 < s i) (hq : 0 < q) (hn : h ≤ n) (eq : n+h = 2*k)
    (spectral : ∀ A D, Fits A (spectrum s) D k →
      LogBound (tailProducts h s) (likeProducts A D)) :
    IsLeast (costs s k q) (pairSum h (fun i => s i ^ q)^2) := by
  refine ⟨attainMoment p hq hn eq,?_⟩
  rintro v ⟨P,A,D,e,rfl⟩
  have ts (i) : 0 ≤ tailProducts h s i := by
    unfold tailProducts
    split
    · exact mul_nonneg (p _).le (p _).le
    · exact le_rfl
  let f (M : Sq n) (i : Fin n) := (portMap M).singularValues i
  have nn (M : Sq n) (i) : 0 ≤ f M i := (portMap M).singularValues_nonneg i
  have bound := (spectral A D (ofProgram e)).powers ts
    (fun i => mul_nonneg (nn A i) (nn D i)) hq
  have lhs : pairSum h (fun i => s i ^ q) = ∑ i, tailProducts h s i ^ q := by
    apply sum_congr rfl
    intro i _
    unfold tailProducts
    split
    · exact (Real.mul_rpow (p _).le (p _).le).symm
    · exact (Real.zero_rpow hq.ne').symm
  rw [lhs]
  refine (pow_le_pow_left₀ (sum_nonneg fun i _ => Real.rpow_nonneg (ts i) q) bound 2).trans ?_
  have pow (M : Sq n) (i : Fin n) : (f M i^q)^2 = (f M i^2)^q := by
    rw [← Real.rpow_mul_natCast (nn M i),← Real.rpow_natCast_mul (nn M i),mul_comm]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => f A i ^ q) (fun i => f D i ^ q)
  simp_rw [pow,← fun i => Real.mul_rpow (z := q) (nn A i) (nn D i)] at cs
  exact cs

end Incidence.Pure
