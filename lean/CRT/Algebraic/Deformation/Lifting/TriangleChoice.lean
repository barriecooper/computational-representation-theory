module

public import CRT.Algebraic.Deformation.Lifting.TriangleRows
public import CRT.Algebraic.Deformation.Lifting.RadiusBudget

/-!
# Sharp triangle comparison
The slope is strict away from two exceptional cases. At unit radius the
constant row resolves the extra tie. Use triangleRigid with either noise model.
-/

@[expose] public section
noncomputable section
namespace Incidence.BilinearTensor.Noisy
open Matrix Polynomial
open scoped ComplexConjugate

variable {u : Fin 3 → ℂ} {H δ r : ℝ} {E : (Fin 3 → ℂ) → Prop}

/-- Exact slope sum, using the unnormalised node sum. -/
theorem slopeSum (hr : 0 < r) (circle : ∀ j, ‖u j‖ = r) (inj : Function.Injective u) :
    ∑ l, ‖((nodeMatrix u)⁻¹ * high u) 1 l‖ =
      r*‖triSum u‖ + r*|r^2-‖triSum u‖^2| := by
  have p : ‖triProd u‖ = r^3 := by simp [triProd,circle];ring
  have w := congrArg norm (pairIdentity circle)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,p,
    RCLike.norm_conj] at w
  have e : (triProd u - triSum u * triPair u)*(r:ℂ)^2 =
      triProd u * ((r^2-‖triSum u‖^2:ℝ):ℂ) := by
    rw [sub_mul,mul_assoc _ (triPair u),pairIdentity circle,
      mul_left_comm (triSum u),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have q := congrArg norm e
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,p] at q
  obtain ⟨a,b⟩ := triangleColumns inj
  change ∑ l : Fin 2, _ = _
  rw [Fin.sum_univ_two,a 1,b 1]
  change ‖-triPair u‖ + ‖triProd u - triSum u * triPair u‖ = _
  rw [norm_neg]
  apply mul_right_cancel₀ (show r^2 ≠ 0 by positivity)
  rw [add_mul,w,q]
  ring

/-- The exceptional nonzero tie in the slope estimate requires unit radius. -/
theorem slopeStrict (hr : 0 < r) (hu : r < 1) {x : ℝ} (hx : 0 < x) :
    r^3 < r*x + r*|r^2-x^2| := by
  rcases le_or_gt x r with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.le h 2))]
    nlinarith [mul_pos (mul_pos hr hx) (sub_pos.mpr (h.trans_lt hu))]
  nlinarith [mul_pos hr (sub_pos.mpr h),mul_nonneg hr.le (abs_nonneg (r^2-x^2)),
    mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hu)]

/-- A triangle attaining the Fourier value is regular unless both budgets vanish. -/
theorem triangleRigid (hr : 0 < r) (hu : r ≤ 1) (hp : 0 ≤ H) (hd : 0 ≤ δ)
    (nonzero : 0 < H ∨ 0 < δ) (circle : ∀ j, ‖u j‖ = r) (noise : Noise E δ)
    (f : Possible u H E (envelope 3 H δ r)) : Regular u := by
  have hn : 2 ≤ 3 := by decide
  have inj := distinct hn hp (noise.inside 0 (fun _ => by simpa using hd)) f
  by_cases h : H = 0
  · subst H
    rw [noTail hn hd hr hu] at f
    exact lastRigid hn hr hp (nonzero.resolve_left (lt_irrefl _)) circle noise f
  have ph := hp.lt_of_ne (Ne.symm h)
  by_cases s : triSum u = 0
  · have b : triPair u = 0 := by
      have t := pairIdentity circle
      rw [s,map_zero,mul_zero] at t
      exact (mul_eq_zero.mp t).resolve_right (pow_ne_zero _ (by exact_mod_cast hr.ne'))
    have e (j) : u j^3 = triProd u := by
      have w : u j^3 = triSum u*u j^2 - triPair u*u j + triProd u := by
        fin_cases j <;> simp [triSum,triPair,triProd] <;> ring
      simpa [s,b] using w
    exact fun i j => (e i).trans (e j).symm
  have x := norm_pos_iff.mpr s
  unfold envelope at f
  rcases le_total (H*r^3 + δ/r^(3-2)) (δ/r^(3-1)) with l|l
  · rw [max_eq_right l] at f
    have y : 0 < δ := by
      by_contra! t
      have := le_antisymm t hd
      rw [this,zero_div,zero_div,add_zero] at l
      exact (not_lt_of_ge l) (by positivity)
    exact lastRigid hn hr hp y circle noise f
  rw [max_eq_left l] at f
  rcases hu.eq_or_lt with e|e
  · subst r
    have v := rowFloor hn hr hp hd circle noise f 0
    obtain ⟨a,b⟩ := triangleColumns inj
    rw [Fin.sum_univ_two,a 0,b 0] at v
    have p : ‖triProd u‖ = 1 := by simp [triProd,circle]
    simp [p] at v
    exfalso
    nlinarith [mul_pos x ph]
  have v := rowFloor hn hr hp hd circle noise f 1
  rw [slopeSum hr circle inj] at v
  norm_num at v
  exfalso
  nlinarith [mul_lt_mul_of_pos_right (slopeStrict hr e x) ph]

end Incidence.BilinearTensor.Noisy
