module

public import CRT.Analytic.EML.Interface
public import Mathlib.Algebra.Polynomial.Inductions

/-! # Substitution of ordinary truncated polynomials at a moving base -/

@[expose] public section
noncomputable section
namespace Incidence.GermCorrection
open scoped Polynomial Topology
open Filter

def asFunction (p : ℂ[X]) (x : ℂ) := p.eval x

theorem regular (p : ℂ[X]) (x : ℂ) : AnalyticAt ℂ (asFunction p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show asFunction (p+q) = asFunction p + asFunction q from
      funext fun t => Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    rw [show asFunction (Polynomial.monomial n a) = fun t => a*t^n from
      funext fun _ => Polynomial.eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

theorem divide (p : ℂ[X]) : dslope (asFunction p) 0 = asFunction p.divX := by
  have e (x : ℂ) : x * asFunction p.divX x + p.coeff 0 = asFunction p x := by
    have h := congrArg (fun r : ℂ[X] => r.eval x) p.X_mul_divX_add
    simpa only [asFunction,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] using h
  have ne (x : ℂ) (hx : x ≠ 0) : dslope (asFunction p) 0 x = asFunction p.divX x := by
    rw [dslope_of_ne _ hx,slope_def_field,sub_zero,div_eq_iff hx,← e x,← e 0]
    simp [mul_comm]
  funext x
  by_cases hx : x = 0
  · subst x
    exact tendsto_nhds_unique_of_eventuallyEq
      (((regular p 0).dslope 0).continuousAt.continuousWithinAt (s := {0}ᶜ))
      ((regular p.divX 0).continuousAt.continuousWithinAt (s := {0}ᶜ))
      (eventually_mem_nhdsWithin.mono ne)
  exact ne x hx

theorem coeff_eval (p : ℂ[X]) (k : ℕ) : coeff (asFunction p) k = p.coeff k := by
  induction k generalizing p with
  | zero => exact p.coeff_zero_eq_eval_zero.symm
  | succ k ih => rw [coeff,divide,ih,Polynomial.coeff_divX]

variable {f g : ℂ → ℂ}

/-- Changing the inner germ beyond the cutoff preserves the output jet. -/
theorem truncate_input (hf : AnalyticAt ℂ f (g 0)) (hg : AnalyticAt ℂ g 0)
    (n k : ℕ) (hk : k ≤ n) :
    coeff (f ∘ asFunction (truncation g n)) k = coeff (f ∘ g) k := by
  have low : ∀ j < n+1, coeff (asFunction (truncation g n)) j = coeff g j := by
    intro j hj
    rw [coeff_eval,trunc_coeff _ _ _ (Nat.le_of_lt_succ hj)]
  exact sub_eq_zero.mp ((triangular (regular _ 0) hg hf (Nat.succ_pos n) low k
    (Nat.le_succ_of_le hk)).trans (ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hk))))

/-- The actual polynomial to substitute is centred at the inner constant,
including at nonzero points on a logarithm branch. -/
def compose (f g : ℂ → ℂ) (n : ℕ) :=
  (truncation (fun t => f (t+g 0)) n).comp (truncation g n - Polynomial.C (g 0))

theorem composition (hf : AnalyticAt ℂ f (g 0)) (hg : AnalyticAt ℂ g 0)
    (n k : ℕ) (hk : k ≤ n) :
    (compose f g n).coeff k = coeff (f ∘ g) k := by
  let b := fun t => f (t + g 0)
  let P := truncation b n
  let r := fun t => g t - g 0
  have hr : AnalyticAt ℂ r 0 := hg.sub analyticAt_const
  have rz : r 0 = 0 := sub_self _
  have hb : AnalyticAt ℂ b 0 := hf.comp_of_eq
    (show AnalyticAt ℂ (fun t => t + g 0) 0 from analyticAt_id.add analyticAt_const) (zero_add _)
  have low : ∀ j < n+1, coeff b j = coeff (asFunction P) j := by
    intro j hj
    rw [coeff_eval,trunc_coeff _ _ _ (Nat.le_of_lt_succ hj)]
  obtain ⟨q,hq,e⟩ := factor hb (regular P 0) (n+1) low
  have eq (t : ℂ) : f (g t) - asFunction P (r t) =
      t^(n+1) * (dslope r 0 t ^ (n+1) * q (r t)) := by
    have d : t * dslope r 0 t = r t := by
      simpa [rz] using sub_smul_dslope r 0 t
    rw [← mul_assoc,← mul_pow,d]
    simpa only [b,r,sub_add_cancel] using e (r t)
  have u := extract (hf.comp hg) ((regular P _).comp hr)
    (((hr.dslope 0).pow (n+1)).mul (hq.comp_of_eq hr rz)) (n+1) eq k (Nat.le_succ_of_le hk)
  rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hk)),sub_eq_zero] at u
  let a := fun x => asFunction P (x - g 0)
  have ha : AnalyticAt ℂ a (g 0) := (regular P _).comp (analyticAt_id.sub analyticAt_const)
  have ev : asFunction (compose f g n) = a ∘ asFunction (truncation g n) := by
    funext x
    simp [compose,asFunction,a,P,b]
  rw [← coeff_eval,ev,truncate_input ha hg n k hk]
  exact u.symm

end Incidence.GermCorrection
