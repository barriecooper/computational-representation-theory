module

public import CRT.Algebraic.Deformation.Lifting.GridRisk

/-!
# Angular competitors on one circle
Use pairMinimax for the exact threshold and exactPairTie for noiseless equality.
The hidden quadratic affects both rows. Phase-aligned noise gives two separate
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

/-- A constant-row obstruction and a linear slope obstruction, including noise amplification by the inverse chord. -/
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

/-- Worst of the constant and slope rows, including the hidden quadratic in both. -/
def pairLoss (z : Fin 2 → ℂ) (H δ r : ℝ) :=
  max (H*r^2 + 2*r*δ/‖z 0-z 1‖) (H*‖z 0+z 1‖ + 2*δ/‖z 0-z 1‖)

/-- Read the constant and slope of the line interpolating the two noisy products. -/
def lineRead (z y : Fin 2 → ℂ) (k : Fin 2) : ℂ :=
  if k = 0 then (z 0*y 1-z 1*y 0)/(z 0-z 1) else (y 0-y 1)/(z 0-z 1)

/-- Interpolation on distinct nodes attains the two row bounds. -/
theorem lineUpper (hr : 0 < r) (circle : ∀ i, ‖z i‖ = r) (ne : z 0 ≠ z 1) :
    Risk z H (Box δ) (lineRead z) (pairLoss z H δ r) := by
  intro p a e he k
  have ev (x : ℂ) : p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 := by
    rw [eval_eq_sum_range' (show p.natDegree < 3 by have := a.1;omega)]
    simp [Finset.sum_range_succ]
  have d := sub_ne_zero.mpr ne
  have h := a.2 2 le_rfl
  simp only [lineRead,ev,pairLoss]
  fin_cases k
  · apply le_trans _ (le_max_left _ _)
    simp
    rw [show _ - p.coeff 0 = -(p.coeff 2*z 0*z 1) +
      (z 0*e 1-z 1*e 0)/(z 0-z 1) by field_simp;ring]
    apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul,norm_mul,circle,circle,norm_div]
    refine add_le_add ?_ (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    · rw [sq,← mul_assoc]
      gcongr
    rw [norm_mul,norm_mul,circle,circle]
    nlinarith [he 0,he 1]
  · apply le_trans _ (le_max_right _ _)
    simp
    rw [show _ - p.coeff 1 = p.coeff 2*(z 0+z 1) +
      (e 0-e 1)/(z 0-z 1) by field_simp;ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_div]
    refine add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
    linarith [he 0,he 1]

/-- Exact fixed-pair decision. Align the slope perturbation with the hidden
quadratic when the node sum is nonzero. At zero sum the linear witness suffices. -/
theorem pairMinimax (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (circle : ∀ i, ‖z i‖ = r) (ne : z 0 ≠ z 1) :
    Possible z H (Box δ) L ↔ pairLoss z H δ r ≤ L := by
  refine ⟨fun h => ?_,fun b => ⟨lineRead z,fun p a e m k =>
    (lineUpper hr circle ne p a e m k).trans b⟩⟩
  have w := chordLoss hr hp hd circle ne h
  refine max_le (le_of_max_le_left w) ?_
  by_cases s : z 0+z 1 = 0
  · simpa [s] using le_of_max_le_right w
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have b := norm_pos_iff.mpr s
  let t := δ/(‖z 0+z 1‖*‖z 0-z 1‖)
  have pt : 0 ≤ t := by unfold t;positivity
  have m := (quadratic h ((H:ℂ)*z 0*z 1 + (t:ℂ)*(z 0+z 1)^2)
    (-((H+2*t:ℝ):ℂ)*(z 0+z 1)) H (by simp [abs_of_nonneg hp]) (by
      intro i
      have e : ‖(t:ℂ)*(z 0+z 1)*(z 0-z 1)‖ = δ := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pt]
        unfold t
        field_simp
      fin_cases i
      · apply le_of_eq
        convert (norm_neg _).trans e using 2
        push_cast
        ring
      · apply le_of_eq
        convert e using 2
        push_cast
        ring)).2
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ H+2*t by positivity)] at m
  apply le_trans (le_of_eq ?_) m
  unfold t
  field_simp

/-- At zero noise all distinct pairs tie if the tail vanishes.
With a positive cap the node sum must be no larger than the squared radius. -/
theorem exactPairTie (hp : 0 ≤ H) (z : Fin 2 → ℂ) (r : ℝ) :
    pairLoss z H 0 r = envelope 2 H 0 r ↔ H = 0 ∨ ‖z 0+z 1‖ ≤ r^2 := by
  simp only [pairLoss,envelope,mul_zero,zero_div,add_zero,
    max_eq_left (show 0 ≤ H*r^2 by positivity),max_eq_left_iff]
  rcases hp.eq_or_lt with e|e
  · simp [← e]
  simp [e.ne',mul_le_mul_iff_right₀ e]

/-- Antipodal nodes recover exactly the two-coordinate Fourier envelope. -/
theorem antipodal (hr : 0 < r) (circle : ∀ i, ‖z i‖ = r) (eq : z 0+z 1 = 0)
    (H δ : ℝ) : pairLoss z H δ r = envelope 2 H δ r := by
  have e : ‖z 0-z 1‖ = 2*r := by
    rw [show z 0-z 1 = z 0+z 0 by linear_combination -eq,← two_mul,norm_mul,circle]
    norm_num
  simp only [pairLoss,eq,norm_zero,mul_zero,zero_add,e,envelope,
    show 2-2 = (0:ℕ) by decide,show 2-1 = (1:ℕ) by decide,pow_zero,div_one,pow_one]
  congr 1 <;> field_simp

/-- For positive noise the Fourier value is achieved precisely at antipodes. -/
theorem noisyPairTie (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 < δ)
    (circle : ∀ i, ‖z i‖ = r) (ne : z 0 ≠ z 1) :
    pairLoss z H δ r = envelope 2 H δ r ↔ z 0+z 1 = 0 := by
  refine ⟨fun e => Classical.byContradiction fun off => ?_,fun eq => antipodal hr circle eq H δ⟩
  exact lt_irrefl _ (angular hr hp hd circle off ((pairMinimax hr hp hd.le circle ne).mpr e.le))

/-- The exact pair and cyclic-grid decisions agree on the actual compiler grid. -/
theorem gridPair (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ H) (hd : 0 ≤ δ) :
    pairLoss (grid r) H δ r = envelope 2 H δ r := by
  have c : ∀ i : Fin 2, ‖grid r i‖ = r := by
    intro i
    simp [grid,norm_pow,root_norm,abs_of_pos hr]
  have g := fun L => minimax (n := 2) (L := L) le_rfl hr hu hd hp (box_noise 2 δ)
  have ne : grid r (0 : Fin 2) ≠ grid r 1 :=
    fun e => coincident hp hd e ((g _).mpr le_rfl)
  have p := fun L => pairMinimax (L := L) hr hp hd c ne
  exact le_antisymm ((p _).mp ((g _).mpr le_rfl)) ((g _).mp ((p _).mpr le_rfl))

end Incidence.BilinearTensor.Noisy
