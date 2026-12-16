module

public import CRT.Analytic.EML.Results.SharedCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Weighted repair on the line of attainable gate coefficients -/

@[expose] public section
noncomputable section
namespace Incidence.EMLCircuit.SharedCorrection
open Complex

def centre (a b : ℝ) (u v : ℂ) := (a • u + b • v) / ((a+b : ℝ) : ℂ)

private theorem coordinate (a b x u v : ℝ) (h : a+b ≠ 0) :
    a * (x-u)^2 + b * (x-v)^2 =
      a*b/(a+b) * (u-v)^2 + (a+b) * (x-(a*u+b*v)/(a+b))^2 := by
  field_simp
  ring

theorem variance (a b : ℝ) (x u v : ℂ) (h : 0 < a+b) :
    a * normSq (x-u) + b * normSq (x-v) =
    a*b/(a+b) * normSq (u-v) + (a+b) * normSq (x-centre a b u v) := by
  simp only [normSq_apply,centre,sub_re,sub_im,div_ofReal_re,div_ofReal_im,
    add_re,add_im,smul_re,smul_im,smul_eq_mul]
  have r := coordinate a b x.re u.re v.re h.ne'
  have i := coordinate a b x.im u.im v.im h.ne'
  linear_combination r + i

/-- The target pair is parametrized by the independently requested
input changes u and v. Its output is (exp(1) u, -v). -/
def loss (a b : ℝ) (u v p q : ℂ) :=
  a * normSq (p - exp 1 * u) + b * normSq (q - (-v))

theorem exact_loss {n : ℕ} (hn : 0 < n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u v p q : ℂ) (feasible : Joint n p q) :
    let w := a * normSq (exp 1)
    loss a b u v p q =
      w*b/(w+b) * normSq (u-v) + (w+b) * normSq (-q - centre w b u v) := by
  intro w
  have pos : 0 < w := mul_pos ha (normSq_pos.mpr (exp_ne_zero _))
  rw [loss,(line hn p q).mp feasible,
    show -(exp 1 * q) - exp 1 * u = exp 1 * (-q-u) by ring,
    show q - -v = -(-q-v) by ring,normSq_mul,normSq_neg]
  rw [← mul_assoc]
  exact variance w b (-q) u v (add_pos pos hb)

theorem optimum {n : ℕ} (hn : 0 < n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u v : ℂ) :
    let w := a * normSq (exp 1)
    let m := centre w b u v
    let price := w*b/(w+b) * normSq (u-v)
    Joint n (exp 1 * m) (-m) ∧ loss a b u v (exp 1 * m) (-m) = price ∧
    ∀ p q, Joint n p q → price ≤ loss a b u v p q ∧
      (loss a b u v p q = price ↔ p = exp 1 * m ∧ q = -m) := by
  intro w m price
  have pos : 0 < w+b := add_pos (mul_pos ha (normSq_pos.mpr (exp_ne_zero _))) hb
  have ok : Joint n (exp 1 * m) (-m) := by simp [line hn]
  refine ⟨ok,?_,fun p q e => ?_⟩
  · rw [exact_loss hn a b ha hb u v _ _ ok]
    simp [price,m,w]
  rw [exact_loss hn a b ha hb u v _ _ e]
  refine ⟨le_add_of_nonneg_right (mul_nonneg pos.le (normSq_nonneg _)),?_⟩
  change price + (w+b)*normSq (-q-m) = price ↔ _
  rw [add_eq_left,mul_eq_zero,or_iff_right pos.ne',normSq_eq_zero,sub_eq_zero]
  constructor
  · intro h
    rw [← h,(line hn p q).mp e]
    simp
  rintro ⟨_,rfl⟩
  exact neg_neg _

end Incidence.EMLCircuit.SharedCorrection
