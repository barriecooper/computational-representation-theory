module

public import CRT.Algebraic.Deformation.Lifting.GridSlots

/-!
# The two worst coordinates
A single noise interface covers the box and aggregate ball. It bounds
the average absolute error and admits every constant-modulus extremizer.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Polynomial
variable {n : ℕ} {H δ r L : ℝ} {E : (Fin n → ℂ) → Prop}

/-- Uniform independent absolute error bounds. -/
def Box (δ : ℝ) (e : Fin n → ℂ) := ∀ i, ‖e i‖ ≤ δ

/-- Sandwich the admissible errors between a box and a total absolute cap. -/
structure Noise (E : (Fin n → ℂ) → Prop) (δ : ℝ) : Prop where
  /-- Every box error is available for the lower bound. -/
  inside : ∀ e, Box δ e → E e
  /-- A common bound on the sum of moduli. -/
  outside : ∀ e, E e → ∑ j, ‖e j‖ ≤ n * δ

/-- The pointwise model satisfies both requirements. -/
theorem box_noise (n : ℕ) (δ : ℝ) : Noise (n := n) (Box δ) δ := by
  refine ⟨fun _ h => h,fun e h => ?_⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => ‖e j‖) δ (fun i _ => h i)

/-- Maximum loss on the n requested coefficients. -/
def envelope (n : ℕ) (H δ r : ℝ) := max (H*r^n + δ/r^(n-2)) (δ/r^(n-1))

/-- Absolute inverse-row bound at coordinate k. -/
theorem row_bound (hr : 0 < r) (noise : Noise E δ) (e) (m : E e) (k : Fin n) :
    ‖decode r e k‖ ≤ δ/r^k.val := by
  have np : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  apply le_trans (norm_sum_le _ _)
  simp_rw [norm_mul,weight_norm hr]
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (noise.outside e m) (by positivity))
  exact le_of_eq (by field_simp)

/-- No wrap is possible in the last coordinate. -/
theorem upper (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ δ) (noise : Noise E δ) :
    Risk (grid r) H E (decode r) (envelope n H δ r) := by
  intro p a e m k
  rw [residual hr p a.1]
  have b := row_bound hr noise e m k
  have u := k.isLt
  by_cases t : k.val = n-1
  · rw [coeff_eq_zero_of_natDegree_lt (by have := a.1;omega),mul_zero,zero_add]
    rw [t] at b
    exact b.trans (le_max_right _ _)
  apply le_trans (norm_add_le _ _) (le_trans _ (le_max_left _ _))
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_comm H]
  exact add_le_add (mul_le_mul_of_nonneg_left (a.2 _ (by omega)) (by positivity))
    (b.trans (div_le_div_of_nonneg_left hd (by positivity)
      (pow_le_pow_of_le_one hr.le hu (by omega))))

/-- A box-sized response can be cancelled under any sandwich model. -/
theorem erase (noise : Noise E δ) {z : Fin n → ℂ} (h : Possible z H E L)
    (p : ℂ[X]) (a : Allowed n H p) (b : ∀ i, ‖p.eval (z i)‖ ≤ δ) (k : Fin n) :
    ‖p.coeff k.val‖ ≤ L :=
  hidden h p a (noise.inside _ b) (noise.inside _ (by intro i;simpa using b i)) k

private theorem unit_noise (hr : 0 < r) (hd : 0 ≤ δ) (j : Fin n) (k : ℕ) :
    ‖((δ/r^k : ℝ) : ℂ) * grid r j ^ k‖ = δ := by
  rw [norm_mul,norm_pow,radius hr,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The last monomial with a character-phase error forces the pure noise term. -/
theorem last_loss (hn : 2 ≤ n) (hr : 0 < r) (hd : 0 ≤ δ) (ha : 0 ≤ H)
    (noise : Noise E δ) (h : Possible (grid r) H E L) : δ/r^(n-1) ≤ L := by
  let p : ℂ[X] := C ((δ/r^(n-1) : ℝ) : ℂ) * X^(n-1)
  have a : Allowed n H p := by
    refine ⟨natDegree_mul_le.trans ?_,?_⟩
    · rw [natDegree_C,natDegree_X_pow];omega
    intro j hj
    simp [p,show j ≠ n-1 by omega,ha]
  have t := erase noise h p a (fun i => by
    simpa [p] using (unit_noise hr hd i (n-1)).le) ⟨n-1,by omega⟩
  simpa [p,abs_of_nonneg hd,abs_of_pos hr] using t

/-- The two-term product hides a full alias in addition to the noise. -/
theorem wrap_loss (hn : 2 ≤ n) (hr : 0 < r) (hd : 0 ≤ δ) (ha : 0 ≤ H)
    (noise : Noise E δ) (h : Possible (grid r) H E L) : H*r^n + δ/r^(n-2) ≤ L := by
  let k := n-2
  let x := H*r^n + δ/r^k
  let p : ℂ[X] := C (x : ℂ) * X^k - C (H : ℂ) * X^(n+k)
  have u : k < n := by unfold k;omega
  have a : Allowed n H p := by
    refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_)),?_⟩
    · rw [natDegree_C,natDegree_X_pow];omega
    · rw [natDegree_C,natDegree_X_pow];unfold k;omega
    intro j hj
    simp only [p,coeff_sub,coeff_C_mul_X_pow,ite_eq_right (show j ≠ k by omega)]
    split <;> simp [abs_of_nonneg ha,ha]
  have b (i : Fin n) : ‖p.eval (grid r i)‖ ≤ δ := by
    have e : p.eval (grid r i) = ((δ/r^k : ℝ) : ℂ) * grid r i ^ k := by
      simp only [p,eval_sub,eval_mul,eval_C,eval_pow,eval_X,pow_add,wraps,x]
      push_cast
      ring
    rw [e,unit_noise hr hd]
  have t := erase noise h p a b ⟨k,u⟩
  have xp : 0 ≤ x := by unfold x;positivity
  simpa [p,show n ≠ 0 by omega,abs_of_nonneg xp] using t

/-- Exact minimax decision against every function of the product samples. -/
theorem minimax (hn : 2 ≤ n) (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ δ) (ha : 0 ≤ H)
    (noise : Noise E δ) : Possible (grid r) H E L ↔ envelope n H δ r ≤ L := by
  refine ⟨fun h => max_le (wrap_loss hn hr hd ha noise h) (last_loss hn hr hd ha noise h),?_⟩
  exact fun m => ⟨decode r,fun p a e b k => (upper hr hu hd noise p a e b k).trans m⟩

end Incidence.BilinearTensor.Noisy
