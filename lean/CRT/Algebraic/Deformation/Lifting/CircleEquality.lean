module

public import CRT.Algebraic.Deformation.Lifting.SparseCircle
public import CRT.Algebraic.Deformation.Lifting.SaturatedRow

/-!
# Uniqueness on every common circle from dimension three
At the unit radius the constant row is decisive. Below one, shift to the
penultimate row and use strict slack in every lower coefficient.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {r : ℝ}

private theorem unitTie (hn : 3 ≤ n) (inj : Function.Injective z)
    (circle : ∀ j, ‖z j‖ = 1) (k : Fin n) (hk : k.val = 0)
    (b : ∑ l, ‖response z k l‖ ≤ 1) : Regular z := by
  have h : 2 ≤ n := by omega
  let i : Fin (n-1) := ⟨0,by omega⟩
  have e : ‖(vanish z).coeff 0‖ = 1 := by simp [vanishZero,circle]
  have w (l : Fin (n-1)) (ne : l ≠ i) : (vanish z).coeff (n+l.val-0) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have : l.val ≠ 0 := fun u => ne (Fin.ext u)
    rw [vanishDegree];omega
  have only (l) (ne : l ≠ i) : response z k l = 0 := by
    apply slackZero h inj k (Nat.zero_le _) ?_ ?_ l
    · rw [w l ne,norm_zero];exact zero_lt_one
    · simpa [hk,e] using b
    intro j
    by_cases t : j = i
    · simp [t,i,vanishTop]
    rw [w j t,norm_zero];exact zero_le_one
  have nz : response z k i ≠ 0 := by
    have a := singleShift h inj k i only (Nat.zero_le _)
    intro v
    simp [v,hk] at a
    simp [a] at e
  apply sparseRegular hn one_pos circle inj 1 (Or.inl rfl)
  intro j hj jn ne
  have u := singleShift h inj k i only (show n-j ≤ n-2 by omega)
  rw [coeff_mul_X_pow',ite_eq_right (by omega),show n+i.val-(n-j) = j by
    change n+0-(n-j) = j;omega] at u
  exact (mul_eq_zero.mp (neg_eq_zero.mp u.symm)).resolve_left nz

private theorem strictCap (hn : 3 ≤ n) (hr : 0 < r) (hu : r < 1) (hp : 0 < H) (hd : 0 ≤ δ)
    (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ)
    (f : Possible z H E (H*r^n+δ/r^(n-2))) (j : ℕ) (hj : j < n) :
    ‖(vanish z).coeff j‖ < 1 := by
  by_contra! t
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => ‖(vanish z).coeff i.val‖) Finset.univ_nonempty
  let m := ‖(vanish z).coeff i.val‖
  have hm : 1 ≤ m := t.trans (hi ⟨j,hj⟩ (Finset.mem_univ _))
  have pm := zero_lt_one.trans_le hm
  have cap (l : ℕ) : ‖(vanish z).coeff l‖ ≤ m := by
    rcases lt_trichotomy l n with u|u|u
    · exact hi ⟨l,u⟩ (Finset.mem_univ _)
    · rwa [u,vanishTop,norm_one]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [vanishDegree];exact u),norm_zero]
    exact pm.le
  let k : Fin n := ⟨max i.val (n-2),by omega⟩
  have lk : n-2 ≤ k.val := le_max_right _ _
  have u := shiftBound (by omega : 2 ≤ n) hr hp.le hd (fun j => (circle j).le)
    noise f i k (le_max_left _ _) (by change max i.val (n-2)-i.val ≤ _;omega) pm cap
  rw [div_mul_cancel₀ _ pm.ne'] at u
  have d : δ/r^(n-2) ≤ δ/r^k.val := div_le_div_of_nonneg_left hd (by positivity)
    (pow_le_pow_of_le_one hr.le hu.le lk)
  linarith [mul_lt_of_lt_one_right hp (pow_lt_one₀ hr.le hu (show n ≠ 0 by omega))]

private theorem innerTie (hn : 3 ≤ n) (inj : Function.Injective z)
    (hr : 0 < r) (circle : ∀ j, ‖z j‖ = r)
    (k : Fin n) (hk : k.val = n-2) (b : ∑ l, ‖response z k l‖ ≤ r^n)
    (cap : ∀ j, j < n → ‖(vanish z).coeff j‖ < 1) : Regular z := by
  have h : 2 ≤ n := by omega
  let i : Fin (n-1) := ⟨n-2,by omega⟩
  have v (l : Fin (n-1)) (ne : l ≠ i) : n+l.val-(n-2) < n := by
    have : l.val ≠ n-2 := fun e => ne (Fin.ext e)
    omega
  have only (l) (ne : l ≠ i) : response z k l = 0 := by
    apply slackZero h inj k (le_refl (n-2)) ?_ ?_ l (cap _ (v l ne))
    · simpa [hk,coeff_mul_X_pow',vanishZero,circle] using b
    intro j
    by_cases t : j = i
    · rw [show n+j.val-(n-2) = n by rw [t];change n+(n-2)-(n-2) = n;omega,vanishTop,norm_one]
    exact (cap _ (v j t)).le
  apply sparseRegular hn hr circle inj (n-1) (Or.inr rfl)
  intro j hj jn ne
  have u := singleShift h inj k i only (show n-2-j ≤ n-2 by omega)
  have q : n < n+i.val-(n-2-j) := by change n < n+(n-2)-(n-2-j);omega
  rw [coeff_mul_X_pow',ite_eq_left (by omega),show k.val-(n-2-j) = j by omega,
    show (vanish z).coeff (n+i.val-(n-2-j)) = 0 from coeff_eq_zero_of_natDegree_lt (by rw [vanishDegree];exact q),mul_zero,neg_zero] at u
  exact u

/-- For n at least three the Fourier value forces regular angles whenever either
cap is positive. No assumption of a linear estimator or fixed error phase. -/
theorem circleRigid (hn : 3 ≤ n) (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (nonzero : 0 < H ∨ 0 < δ) (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ)
    (f : Possible z H E (envelope n H δ r)) : Regular z := by
  have h : 2 ≤ n := by omega
  have inj := distinct h hp (noise.inside 0 (fun _ => by simpa using hd)) f
  rcases hp.eq_or_lt with e|p
  · subst H
    rw [noTail h hd hr hu] at f
    exact lastRigid h hr hp (nonzero.resolve_left (lt_irrefl _)) circle noise f
  unfold envelope at f
  rcases le_total (H*r^n + δ/r^(n-2)) (δ/r^(n-1)) with l|l
  · rw [max_eq_right l] at f
    have y : 0 < δ := by
      by_contra! t
      rw [le_antisymm t hd,zero_div,zero_div,add_zero] at l
      exact (not_lt_of_ge l) (by positivity)
    exact lastRigid h hr hp y circle noise f
  rw [max_eq_left l] at f
  rcases hu.eq_or_lt with e|e
  · subst r
    let k : Fin n := ⟨0,by omega⟩
    apply unitTie hn inj circle k rfl
    have w := rowFloor h hr hp hd circle noise f k
    simp only [one_pow,div_one,mul_one,add_le_add_iff_right] at w
    exact (mul_le_mul_iff_left₀ p).mp (by simpa [response] using w)
  let k : Fin n := ⟨n-2,by omega⟩
  apply innerTie hn inj hr circle k rfl _ (strictCap hn hr e p hd circle noise f)
  have w := rowFloor h hr hp hd circle noise f k
  rw [show k.val = n-2 from rfl,add_le_add_iff_right,mul_comm H] at w
  exact (mul_le_mul_iff_left₀ p).mp w

end Incidence.BilinearTensor.Noisy
