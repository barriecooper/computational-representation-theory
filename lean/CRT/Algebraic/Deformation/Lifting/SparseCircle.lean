module

public import CRT.Algebraic.Deformation.Lifting.RegularReadout

/-!
# Sparse node polynomials on circles
If only one intermediate term remains, the corresponding powers lie on two
circles. Three distinct intersections force the intermediate term to vanish.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {r : ℝ}

/-- The monic coefficient at the full sample count. -/
theorem vanishTop (z : Fin n → ℂ) : (vanish z).coeff n = 1 := by
  have m : (vanish z).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  simpa only [vanishDegree] using m.coeff_natDegree

private theorem twoCircles (hn : 3 ≤ n) {x : Fin n → ℂ} (inj : Function.Injective x)
    {a b : ℂ} (nb : b ≠ 0) {s t : ℝ} (u : ∀ i, ‖x i‖ = s)
    (v : ∀ i, ‖a*x i+b‖ = t) : a = 0 := by
  let p : ℂ[X] := C (a*conj b)*X^2 +
    C (a*conj a*(s:ℂ)^2+b*conj b-(t:ℂ)^2)*X^1 + C (b*conj a*(s:ℂ)^2)*X^0
  have e : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj
    · intro i
      have m := Complex.mul_conj (x i)
      have l := Complex.mul_conj (a*x i+b)
      rw [Complex.normSq_eq_norm_sq,u] at m
      rw [Complex.normSq_eq_norm_sq,v,map_add,map_mul] at l
      push_cast at m l
      simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X]
      linear_combination x i*l - (a*x i+b)*conj a*m
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ hn
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
      (natDegree_mul_le.trans ?_))
    all_goals simp only [natDegree_C,natDegree_X_pow];decide
  have h := congrArg (fun q : ℂ[X] => q.coeff 2) e
  simpa only [p,coeff_add,coeff_C_mul_X_pow,ite_true,ite_false,show (2:ℕ) ≠ 1 by decide,
    show (2:ℕ) ≠ 0 by decide,add_zero,coeff_zero,mul_eq_zero,map_eq_zero,nb,or_false] using h

/-- A single possible intermediate coefficient at 1 or n−1 forces regularity. -/
theorem sparseRegular (hn : 3 ≤ n) (hr : 0 < r) (circle : ∀ j, ‖z j‖ = r)
    (inj : Function.Injective z) (k : ℕ) (hk : k = 1 ∨ k = n-1)
    (h : ∀ j, 0 < j → j < n → j ≠ k → (vanish z).coeff j = 0) : Regular z := by
  let a := (vanish z).coeff k
  let b := (vanish z).coeff 0
  have nb : b ≠ 0 := norm_pos_iff.mp (by simp [b,vanishZero,circle];positivity)
  have e (i) : a*z i^k + b = -z i^n := by
    have m := vanishEval z i
    rw [eval_eq_sum_range' (show (vanish z).natDegree < n+1 by rw [vanishDegree];omega),
      Finset.sum_range_succ,vanishTop,one_mul] at m
    have w : ∑ j ∈ Finset.range n, (vanish z).coeff j * z i^j = a*z i^k + b := by
      rw [← Finset.sum_subset (s₁ := {k,0}) (by
        intro j hj
        simp at hj
        rw [Finset.mem_range];omega) (by
          intro j hj ne
          simp at hj ne
          rw [h j (by omega) hj ne.1,zero_mul])]
      simp [a,b,show k ≠ 0 by omega]
    rw [w] at m
    exact eq_neg_of_add_eq_zero_left m
  have j : Function.Injective (fun i => z i^k) := by
    intro i l w
    change z i^k = z l^k at w
    apply inj
    rcases hk with h|h
    · simpa [h] using w
    have q : z i^n = z l^n := by
      apply neg_injective
      rw [← e,← e,w]
    rw [show n = k+1 by omega,pow_succ,pow_succ,w] at q
    exact mul_left_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp (hr.trans_eq (circle l).symm))) q
  have t : a = 0 := twoCircles hn j nb (s := r^k) (t := r^n)
    (fun i => by rw [norm_pow,circle]) (fun i => by rw [e,norm_neg,norm_pow,circle])
  intro i l
  apply neg_injective
  rw [← e,← e,t,zero_mul,zero_mul]

end Incidence.BilinearTensor.Noisy
