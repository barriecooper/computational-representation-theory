module

public import CRT.Algebraic.Observation.WireNoise

/-!
# One fixed quadratic jet with unbounded exact cost

After affine alignment at one and division by the binomial coefficient,
each extra wire starts with the same square. `fixedJetPrice` prices the
entire normalized wire on the complex line, not its truncation.
-/

@[expose] public section
noncomputable section
namespace Incidence.Transcript
open MELMultivariateArithmetic MELMultivariateFiltration
open Polynomial

/-- The normalized wire in local coordinates h = x - 1. -/
def aligned (m : ℕ) : Polynomial ℂ :=
  let n : ℕ := 2^m
  C (n.choose 2 : ℂ)⁻¹ * ((X+1)^n - 1 - C (n : ℂ)*X)

/-- The same normal square can belong to an observable of arbitrarily
large minimum product count, even with the original input available. -/
theorem fixedJetPrice {m : ℕ} (hm : 1 ≤ m) :
    (aligned m).coeff 0 = 0 ∧ (aligned m).coeff 1 = 0 ∧ (aligned m).coeff 2 = 1 ∧
    IsLeast {k | Computes flat (fun x _ => (aligned m).eval (x-1) : ℂ → Fin 1 → ℂ) k} m := by
  let n : ℕ := 2^m
  let c : ℂ := n.choose 2
  have hn : 2 ≤ n := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hm
  have hc : c ≠ 0 := by unfold c; exact_mod_cast (Nat.choose_pos hn).ne'
  obtain ⟨a,b,d⟩ := centred m
  have val (x : ℂ) : (aligned m).eval (x-1) = c⁻¹ * (x^n - 1 - (n:ℂ)*(x-1)) := by
    simp [aligned,c,n]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [aligned,coeff_C_mul,a,mul_zero]
  · rw [aligned,coeff_C_mul,b,mul_zero]
  · rw [aligned,coeff_C_mul,d]
    exact inv_mul_cancel₀ hc
  · obtain ⟨p,h⟩ := WeightedChart.repeated_square_coordinate m
    refine ⟨p,fun _ => c⁻¹ • (MvPolynomial.X 0 ^ n - 1 -
      (n:ℂ) • (MvPolynomial.X 0 - 1)),?_,?_⟩
    · intro i
      exact p.span.smul_mem _ (p.span.sub_mem (p.span.sub_mem h p.one_mem)
        (p.span.smul_mem _ (p.span.sub_mem (p.input_mem 0) p.one_mem)))
    · intro x i
      simp only [val]
      simp [flat,MvPolynomial.smul_eq_C_mul]
  · rintro k ⟨p,F,hF,e⟩
    apply flatLower
    refine ⟨p,fun _ => c • F 0 + 1 + (n:ℂ) • (MvPolynomial.X 0 - 1),?_,?_⟩
    · intro i
      exact p.span.add_mem (p.span.add_mem (p.span.smul_mem _ (hF 0)) p.one_mem)
        (p.span.smul_mem _ (p.span.sub_mem (p.input_mem 0) p.one_mem))
    · intro x i
      simp only [MvPolynomial.smul_eq_C_mul,map_add,map_mul,map_sub,map_one,
        MvPolynomial.eval_C,MvPolynomial.eval_X,e,val,mul_inv_cancel_left₀ hc]
      change x^n - 1 - (n:ℂ)*(x-1) + 1 + (n:ℂ)*(x-1) = x^n
      ring

end Incidence.Transcript
