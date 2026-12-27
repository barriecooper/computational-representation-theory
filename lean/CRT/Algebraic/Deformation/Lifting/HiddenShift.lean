module

public import CRT.Algebraic.Deformation.Lifting.NodeDecision

/-!
# Shifted invisible polynomials
Use shiftBound to put a large coefficient in the penultimate or last row.
The aligned monomial charges noise in that very row.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate
variable {n : ℕ} {z : Fin n → ℂ} {H L δ : ℝ} {E : (Fin n → ℂ) → Prop}
variable {r : ℝ}

/-- Monic polynomial vanishing on the list, counted with multiplicities. -/
def vanish (z : Fin n → ℂ) := ∏ j, (X - C (z j))

/-- The degree counts all readings. -/
theorem vanishDegree (z : Fin n → ℂ) : (vanish z).natDegree = n := by
  unfold vanish
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

/-- Each listed value is zero. -/
theorem vanishEval (z : Fin n → ℂ) (j : Fin n) : (vanish z).eval (z j) = 0 := by
  rw [vanish,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- The constant term records the geometric product of the radii. -/
theorem vanishZero (z : Fin n → ℂ) :
    ‖(vanish z).coeff 0‖ = ∏ j, ‖z j‖ := by
  simp [coeff_zero_eq_eval_zero,vanish,eval_prod,norm_prod]

/-- A hidden polynomial and a monomial aligned at one low coefficient.
Only the box inclusion of the noise model is needed. -/
theorem alignHidden (hn : 2 ≤ n) (hr : 0 < r) (hd : 0 ≤ δ)
    (circle : ∀ j, ‖z j‖ ≤ r) (noise : Noise E δ) (f : Possible z H E L)
    (p : ℂ[X]) (a : Allowed n H p) (b : ∀ j, p.eval (z j) = 0) (k : Fin n) :
    ‖p.coeff k.val‖ + δ/r^k.val ≤ L := by
  let x := p.coeff k.val
  let t := δ/r^k.val
  have ht : 0 ≤ t := by unfold t;positivity
  obtain ⟨u,hu,e⟩ : ∃ u : ℂ, ‖u‖ = t ∧ ‖x+u‖ = ‖x‖+t := by
    by_cases s : x = 0
    · exact ⟨t,by simp [abs_of_nonneg ht],by simp [s,abs_of_nonneg ht]⟩
    have h := norm_pos_iff.mpr s
    refine ⟨((t/‖x‖:ℝ):ℂ)*x,?_,?_⟩
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      field_simp
    rw [← one_add_mul,← Complex.ofReal_one,← Complex.ofReal_add,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    field_simp
  rw [← show ‖p.coeff k.val+u‖ = ‖p.coeff k.val‖ + δ/r^k.val from e]
  have d : Allowed n H (p+C u*X^k.val) := by
    refine ⟨(natDegree_add_le _ _).trans (max_le a.1 (natDegree_mul_le.trans ?_)),?_⟩
    · rw [natDegree_C,natDegree_X_pow]
      have l := k.isLt
      omega
    intro j hj
    rw [coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero]
    exact a.2 j hj
  have w := erase noise f _ d (by
    intro i
    simp only [eval_add,b,zero_add,eval_mul,eval_C,eval_pow,eval_X,norm_mul,hu,norm_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (circle i) _) ht)
    exact (div_mul_cancel₀ _ (by positivity : r^k.val ≠ 0)).le) k
  simpa [coeff_C_mul_X_pow] using w

/-- Shift a vanishing polynomial so that a selected coefficient and
a sample error contribute together. The shift never raises the degree past 2n−2. -/
theorem shiftBound (hn : 2 ≤ n) (hr : 0 < r) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (disk : ∀ j, ‖z j‖ ≤ r) (noise : Noise E δ) (f : Possible z H E L)
    (i k : Fin n) (ik : i.val ≤ k.val) (gap : k.val-i.val ≤ n-2)
    {m : ℝ} (hm : 0 < m) (cap : ∀ j, ‖(vanish z).coeff j‖ ≤ m) :
    H/m * ‖(vanish z).coeff i.val‖ + δ/r^k.val ≤ L := by
  let p := C ((H/m:ℝ):ℂ) * (vanish z * X^(k.val-i.val))
  have a : Allowed n H p := by
    refine ⟨natDegree_mul_le.trans ?_,?_⟩
    · rw [natDegree_C,zero_add]
      apply natDegree_mul_le.trans
      rw [vanishDegree,natDegree_X_pow];omega
    intro j hj
    unfold p
    rw [coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (cap _) (by positivity : 0 ≤ H/m)).trans_eq
      (div_mul_cancel₀ H hm.ne')
  have t := alignHidden hn hr hd disk noise f p a (by intro j;simp [p,vanishEval]) k
  simpa only [p,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (show k.val-i.val ≤ k.val by omega),
    show k.val-(k.val-i.val) = i.val by omega,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hp hm.le)] using t

/-- One joint lower bound on any list in the unit disk. The product of radii
replaces the Fourier wrap factor. No common radius or injectivity is assumed. -/
theorem diskWrap (hn : 2 ≤ n) (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (disk : ∀ j, ‖z j‖ ≤ r) (noise : Noise E δ) (f : Possible z H E L) :
    H*(∏ j, ‖z j‖) + δ/r^(n-2) ≤ L := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n => ‖(vanish z).coeff i.val‖) Finset.univ_nonempty
  let s := ‖(vanish z).coeff i.val‖
  let m := max 1 s
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  have cap (j : ℕ) : ‖(vanish z).coeff j‖ ≤ m := by
    rcases lt_trichotomy j n with l|l|l
    · exact (hi ⟨j,l⟩ (Finset.mem_univ _)).trans (le_max_right _ _)
    · have mon : (vanish z).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have u := mon.coeff_natDegree
      rw [vanishDegree] at u
      rw [l,u,norm_one]
      exact le_max_left _ _
    rw [coeff_eq_zero_of_natDegree_lt (by rw [vanishDegree];exact l),norm_zero]
    exact hm.le
  let k : Fin n := ⟨max i.val (n-2),by omega⟩
  have ik : i.val ≤ k.val := le_max_left _ _
  have lk : n-2 ≤ k.val := le_max_right _ _
  have gap : k.val-i.val ≤ n-2 := by change max i.val (n-2)-i.val ≤ _;omega
  apply le_trans _ (shiftBound hn hr hp hd disk noise f i k ik gap hm cap)
  refine add_le_add ?_ (div_le_div_of_nonneg_left hd (by positivity)
    (pow_le_pow_of_le_one hr.le hu lk))
  change _ ≤ H/m*s
  rcases le_total s 1 with h|h
  · rw [show m = 1 from max_eq_left h,div_one,← vanishZero]
    exact mul_le_mul_of_nonneg_left (hi ⟨0,by omega⟩ (Finset.mem_univ _)) hp
  rw [show m = s from max_eq_right h,div_mul_cancel₀ _ (zero_lt_one.trans_le h).ne']
  exact mul_le_of_le_one_right hp (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j _ => (disk j).trans hu))

/-- Both branches of the Fourier envelope are necessary on every common circle. -/
theorem circleBound (hn : 2 ≤ n) (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (circle : ∀ j, ‖z j‖ = r) (noise : Noise E δ) (f : Possible z H E L) :
    envelope n H δ r ≤ L := by
  have disk := fun j => (circle j).le
  apply max_le
  · simpa [circle] using diskWrap hn hr hu hp hd disk noise f
  let k : Fin n := ⟨n-1,by omega⟩
  simpa [k] using alignHidden hn hr hd disk noise f 0
    ⟨by simp,fun j _ => by simpa using hp⟩ (by simp) k

end Incidence.BilinearTensor.Noisy
