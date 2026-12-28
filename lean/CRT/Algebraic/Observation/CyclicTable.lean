module

public import CRT.Algebraic.Observation.TriangularLoss

/-!
# Cyclic interpolation at arbitrary product budgets

Each row annihilates the next k−1 nodes, wrapping past the last
node. Two diagonal scalings trade prefix error for reverse growth.
-/

@[expose] public section
noncomputable section
namespace Incidence.Triangular
open Polynomial
variable {n k : ℕ}

/-- Cyclic successor at an offset less than the ambient size. -/
def next (i : Fin n) (a : ℕ) :=
  if i.val+a+1 < n then i.val+a+1 else i.val+a+1-n

/-- Row polynomial before normalization. -/
def rowPoly (k : ℕ) (i : Fin n) : Polynomial ℂ :=
  ∏ a : Fin (k-1), (X - C (next i a.val : ℂ))

/-- The unscaled cardinal readings. -/
def cardinal (k : ℕ) (i j : Fin n) : ℂ :=
  (rowPoly k i).eval (j.val : ℂ) / (rowPoly k i).eval (i.val : ℂ)

private theorem degreeRow (i : Fin n) (p : 0 < k) : (rowPoly k i).natDegree < k := by
  apply lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _)
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

private theorem unitRow (i : Fin n) (q : k ≤ n) : cardinal k i i = 1 := by
  apply div_self
  rw [rowPoly,eval_prod,Finset.prod_ne_zero_iff]
  intro a _
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro e
  have eq := Nat.cast_injective (R := ℂ) e
  unfold next at eq
  split at eq <;> omega

private theorem window (i j : Fin n) (h : cardinal k i j ≠ 0) :
    (i < j → i.val + k ≤ j.val) ∧ (j < i → i.val ≤ j.val + (n-k)) := by
  have nz (a : ℕ) (ha : a < k-1) (e : next i a = j.val) : False := by
    apply h
    unfold cardinal
    rw [rowPoly,eval_prod,Finset.prod_eq_zero (Finset.mem_univ (⟨a,ha⟩ : Fin (k-1))) ?_,zero_div]
    simp [e]
  constructor
  · intro l
    by_contra b
    apply nz (j.val-i.val-1) (by omega)
    unfold next
    split <;> omega
  intro l
  by_contra b
  apply nz (n+j.val-i.val-1) (by omega)
  unfold next
  split <;> omega

/-- The scaled mixed table. -/
def cyclic (n k : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => cardinal k i j * ((t : ℂ)^j.val / (t : ℂ)^i.val)

/-- Explicit factors through k monomials. -/
theorem cyclicRank (n : ℕ) (p : 0 < k) (t : ℝ) : (cyclic n k t).rank ≤ k := by
  let L : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i a =>
    (rowPoly k i).coeff a.val / (rowPoly k i).eval (i.val : ℂ) / (t : ℂ)^i.val
  let R : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun a j =>
    (j.val : ℂ)^a.val * (t : ℂ)^j.val
  have e : cyclic n k t = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [cyclic,Matrix.of_apply,cardinal,eval_eq_sum_range' (degreeRow i p) (j.val : ℂ),
      ← Fin.sum_univ_eq_sum_range,Finset.sum_div,Finset.sum_mul,L,R]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [e]
  exact (Matrix.rank_mul_le_right _ _).trans (by simpa using R.rank_le_card_height)

/-- Pointwise hypothesis on the unscaled table makes the constants
replaceable by exact finite maxima. -/
theorem cyclicBound (q : k ≤ n) {t C : ℝ} (p : 0 < t) (u : t ≤ 1)
    (c : 0 ≤ C) (b : ∀ i j : Fin n, ‖cardinal k i j‖ ≤ C) :
    Control (cyclic n k t) (C*t^k) (C/t^(n-k)) := by
  have e (i j : Fin n) : ‖cyclic n k t i j‖ = ‖cardinal k i j‖ * (t^j.val/t^i.val) := by
    simp [cyclic,norm_pow,abs_of_pos p]
  constructor
  · intro i
    simp [cyclic,unitRow i q,ne_of_gt p]
  · intro i j h
    rw [e]
    by_cases z : cardinal k i j = 0
    · rw [z,norm_zero,zero_mul]; positivity
    apply mul_le_mul (b i j) _ (by positivity) c
    rw [div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_of_le_one p.le u ((window i j z).1 h)
  intro i j h
  rw [e]
  by_cases z : cardinal k i j = 0
  · rw [z,norm_zero,zero_mul]; positivity
  rw [div_eq_mul_one_div C]
  apply mul_le_mul (b i j) _ (by positivity) c
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_of_le_one p.le u ((window i j z).2 h)

/-- A finite uniform constant independent of the degeneration parameter. -/
theorem constants (n k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : Fin n, ‖cardinal k i j‖ ≤ C := by
  let f (i : Fin n) := ∑ j : Fin n, ‖cardinal k i j‖
  have h (i) : 0 ≤ f i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ i, f i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h i),?_⟩
  intro i j
  have a : ‖cardinal k i j‖ ≤ f i :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  exact a.trans ((Finset.single_le_sum (fun l _ => h l) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

/-- Sharp response at rank one. -/
theorem geometric (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (p : 0 < t) (u : t ≤ 1) :
    Control (cyclic n 1 t) t (1/t^(n-1)) := by
  simpa using cyclicBound hn p u zero_le_one (by simp [cardinal,rowPoly])

end Incidence.Triangular
