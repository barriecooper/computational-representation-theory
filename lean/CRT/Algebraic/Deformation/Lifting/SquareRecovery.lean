module

public import CRT.Algebraic.Deformation.Lifting.SharpSupport

/-!
# Square observations with unbounded signal
Start with squareDecision. Its necessary direction uses only the output at zero.
The signal and nuisance coordinates are independent.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate

variable {n m : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} {W : Matrix (Fin n) (Fin m) ℂ}
  {U : (Fin m → ℂ) → Prop} {E : (Fin n → ℂ) → Prop} {L : ℝ}

/-- Guarantee on every compatible signal. The estimator receives only the readings. -/
def SquareRisk (V : Matrix (Fin n) (Fin n) ℂ) (W : Matrix (Fin n) (Fin m) ℂ)
    (U : (Fin m → ℂ) → Prop) (E : (Fin n → ℂ) → Prop)
    (F : (Fin n → ℂ) → Fin n → ℂ) (L : ℝ) :=
  ∀ c h, U h → ∀ e, E e → ∀ k, ‖F (V *ᵥ c + W *ᵥ h + e) k - c k‖ ≤ L

/-- The only test needed for the converse, also on adaptive zero transcripts. -/
def Invisible (V : Matrix (Fin n) (Fin n) ℂ) (W : Matrix (Fin n) (Fin m) ℂ)
    (U : (Fin m → ℂ) → Prop) (E : (Fin n → ℂ) → Prop) (L : ℝ) :=
  ∀ c h, U h → ∀ e, E e → V *ᵥ c + W *ᵥ h + e = 0 → ∀ k, ‖c k‖ ≤ L

/-- Central symmetry turns every decoder into an invisible-signal bound. -/
theorem zeroTest {F} (f : SquareRisk V W U E F L)
    (u : ∀ h, U h → U (-h)) (v : ∀ e, E e → E (-e)) : Invisible V W U E L := by
  intro c h a e b z k
  apply opposite _ (F 0 k)
  · simpa only [z] using f c h a e b k
  simpa only [mulVec_neg,← neg_add,z,neg_zero,Pi.neg_apply] using f (-c) (-h) (u h a) (-e) (v e b) k

/-- A singular low block hides arbitrarily large signals even without perturbations. -/
theorem necessaryUnit (f : Invisible V W U E L) (a : U 0) (b : E 0) : IsUnit V := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y eq
  funext k
  by_contra h
  let t := ((|L|+1:ℝ):ℂ)/(x k-y k)
  have z : V *ᵥ (t • (x-y)) + W *ᵥ 0 + 0 = 0 := by simp [mulVec_smul,mulVec_sub,eq]
  have w := f _ _ a _ b z k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,t,div_mul_cancel₀ _ (sub_ne_zero.mpr h),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < |L|+1 by positivity)] at w
  linarith [le_abs_self L]

/-- For square information the inverse already attains every invisible-signal bound. -/
theorem inverseRisk (hv : IsUnit V) (f : Invisible V W U E L) :
    SquareRisk V W U E (V⁻¹).mulVec L := by
  intro c h a e b k
  have d := (isUnit_iff_isUnit_det V).mp hv
  let x := V⁻¹ *ᵥ (W *ᵥ h + e)
  have z : V *ᵥ (-x) + W *ᵥ h + e = 0 := by
    rw [mulVec_neg,add_assoc]
    simp [x,mulVec_mulVec,mul_nonsing_inv V d]
  rw [add_assoc,mulVec_add,mulVec_mulVec,nonsing_inv_mul V d,one_mulVec,
    Pi.add_apply,add_sub_cancel_left]
  simpa only [Pi.neg_apply,norm_neg] using f (-x) h a e b z k

/-- Independent sharp supports add in the same row. Different rows may require
different witnesses. The family of inequalities expresses an inclusive maximum. -/
theorem squareDecision (hv : IsUnit V)
    (u : ∀ h, U h → U (-h)) (v : ∀ e, E e → E (-e))
    {s t : Fin n → ℝ} (a : ∀ k, Sharp U ((V⁻¹ * W) k) (s k))
    (b : ∀ k, Sharp E (V⁻¹ k) (t k)) :
    (∃ F, SquareRisk V W U E F L) ↔ ∀ k, s k + t k ≤ L := by
  have d := (isUnit_iff_isUnit_det V).mp hv
  constructor
  · rintro ⟨F,f⟩ k
    obtain ⟨h,ah,eh⟩ := (a k).hit
    obtain ⟨e,be,ee⟩ := (b k).hit
    let c := -(V⁻¹ *ᵥ (W *ᵥ h + e))
    have z : V *ᵥ c + W *ᵥ h + e = 0 := by
      rw [add_assoc]
      simp [c,mulVec_neg,mulVec_mulVec,mul_nonsing_inv V d]
    have w := zeroTest f u v c h ah e be z k
    simp only [c,Pi.neg_apply,norm_neg,mulVec_add,mulVec_mulVec,Pi.add_apply] at w
    change ‖(V⁻¹ * W) k ⬝ᵥ h + V⁻¹ k ⬝ᵥ e‖ ≤ L at w
    rw [eh,ee,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] at w
    exact (le_abs_self _).trans w
  intro l
  refine ⟨(V⁻¹).mulVec,?_⟩
  intro c h ah e be k
  rw [add_assoc,mulVec_add,mulVec_mulVec,nonsing_inv_mul V d,one_mulVec,
    Pi.add_apply,add_sub_cancel_left,mulVec_add,mulVec_mulVec,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add ((a k).bound h ah) ((b k).bound e be)).trans (l k))

end Incidence.BilinearTensor.Noisy
