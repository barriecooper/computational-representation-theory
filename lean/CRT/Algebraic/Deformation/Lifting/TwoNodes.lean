module

public import CRT.Algebraic.Deformation.Lifting.GridRisk

/-!
# Angular competitors on one circle
Lagrange interpolation of phase-aligned noise gives two separate
opposite-product obstructions. No linearity of the estimator is used.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Polynomial
variable {z : Fin 2 → ℂ} {r H δ L : ℝ}

private theorem quadratic (h : Possible z H (Box δ) L) (A B T : ℂ)
    (t : ‖T‖ ≤ H) (e : ∀ i, ‖A + B*z i + T*z i^2‖ ≤ δ) :
    ‖A‖ ≤ L ∧ ‖B‖ ≤ L := by
  let p := C A*X^0 + C B*X^1 + C T*X^2
  have a : Allowed 2 H p := by
    refine ⟨(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
      (natDegree_mul_le.trans ?_)),?_⟩
    all_goals try simp
    intro j hj
    simp only [p,coeff_add,coeff_C_mul_X_pow,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega),zero_add]
    split
    · exact t
    simpa using (norm_nonneg T).trans t
  have m := erase (box_noise 2 δ) h p a (by simpa [p] using e)
  constructor
  · simpa only [p,Fin.val_zero,coeff_add,coeff_C_mul_X_pow,ite_true,ite_false,
      zero_ne_one,show (0:ℕ) ≠ 2 by decide,add_zero] using m 0
  · simpa only [p,Fin.val_one,coeff_add,coeff_C_mul_X_pow,ite_true,ite_false,
      one_ne_zero,show (1:ℕ) ≠ 2 by decide,add_zero,zero_add] using m 1

/-- Repeated nodes admit no finite guarantee. -/
theorem coincident (hp : 0 ≤ H) (hd : 0 ≤ δ) (eq : z 0 = z 1) :
    ¬ Possible z H (Box δ) L := by
  intro h
  let u : ℝ := |L|+1
  have m := (quadratic h (-(u:ℂ)*z 0) u 0 (by simpa using hp) (by
    intro i
    fin_cases i <;> simp [eq,hd])).2
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < u by unfold u;positivity)] at m
  unfold u at m
  linarith [le_abs_self L]

/-- Both obstruction sizes, including noise amplification by the inverse chord. -/
theorem chordLoss (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (circle : ∀ i, ‖z i‖ = r) (ne : z 0 ≠ z 1) (h : Possible z H (Box δ) L) :
    max (H*r^2 + 2*r*δ/‖z 0-z 1‖) (2*δ/‖z 0-z 1‖) ≤ L := by
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let u := δ/(r*‖z 0-z 1‖)
  let v := δ/‖z 0-z 1‖
  have pu : 0 ≤ u := by unfold u;positivity
  have pv : 0 ≤ v := by unfold v;positivity
  refine max_le ?_ ?_
  · have m := (quadratic h (((H+2*u:ℝ):ℂ)*z 0*z 1) (-((H+u:ℝ):ℂ)*(z 0+z 1)) H
      (by simp [abs_of_nonneg hp]) (by
        intro i
        have t : ∀ j : Fin 2, ‖(u:ℂ)*z j*(z 0-z 1)‖ = δ := by
          intro j
          rw [norm_mul,norm_mul,circle,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pu]
          unfold u
          field_simp
        fin_cases i
        · apply le_of_eq
          convert (norm_neg _).trans (t 0) using 2
          push_cast
          ring
        · apply le_of_eq
          convert t 1 using 2
          push_cast
          ring)).1
    rw [norm_mul,norm_mul,circle,circle,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ H+2*u by positivity)] at m
    apply le_trans (le_of_eq ?_) m
    unfold u
    field_simp
  have m := (quadratic h (-(v:ℂ)*(z 0+z 1)) ((2*v:ℝ):ℂ) 0 (by simpa using hp) (by
    intro i
    have t : ‖(v:ℂ)*(z 0-z 1)‖ = δ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pv]
      exact div_mul_cancel₀ _ d.ne'
    fin_cases i
    · apply le_of_eq
      convert t using 2
      push_cast
      ring
    · apply le_of_eq
      convert (norm_neg _).trans t using 2
      push_cast
      ring)).2
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2*v by positivity)] at m
  simpa [v,mul_div_assoc] using m

/-- With positive box noise every non-antipodal pair strictly loses to the grid. -/
theorem angular (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 < δ)
    (circle : ∀ i, ‖z i‖ = r) (off : z 0 + z 1 ≠ 0) (h : Possible z H (Box δ) L) :
    envelope 2 H δ r < L := by
  have ne : z 0 ≠ z 1 := fun eq => coincident hp hd.le eq h
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have e : ‖z 0 + z 1‖^2 + ‖z 0-z 1‖^2 = 2*(‖z 0‖^2+‖z 1‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [circle,circle] at e
  have s : ‖z 0-z 1‖ < 2*r := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr off)]
  have b := chordLoss hr hp hd.le circle ne h
  simp only [envelope,show 2-2 = (0:ℕ) by decide,show 2-1 = (1:ℕ) by decide,
    pow_zero,div_one,pow_one]
  refine max_lt (lt_of_lt_of_le (add_lt_add_right ?_ _) (le_of_max_le_left b))
    (lt_of_lt_of_le ?_ (le_of_max_le_right b))
  · rw [lt_div_iff₀ d]
    nlinarith
  rw [div_lt_div_iff₀ hr d]
  nlinarith

end Incidence.BilinearTensor.Noisy
