module

public import CRT.Algebraic.Deformation.GainBanks

/-! # Exact gain budget transfer through any fixed downstream observation

The input ball grows as the weak reading shrinks. Compare free and tied gains at the same
positive radius parameter. The limiting residual depends on which kernel directions survive
and on the norm required to realize each one.
-/

@[expose] public section
noncomputable section
namespace Incidence.GainBanks
open LinearMap Budget
open scoped RealInnerProductSpace
variable {U Z : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable [FiniteDimensional ℝ U] (C : U →ₗ[ℝ] Z) (y : Z) {R : ℝ}

/-- On the free front kernel the back channel rescales the available radius. -/
theorem free (hr : 0 ≤ R) :
    value (cut (C.comp back) (ker front)) y R =
      value C y (Real.sqrt (3 / 2) * R) := by
  let D := cut (C.comp back) (ker front)
  let r := Real.sqrt (3 / 2) * R
  have r0 : 0 ≤ r := by unfold r; positivity
  have r2 : r ^ 2 = 3 / 2 * R ^ 2 := by
    rw [show r = _ from rfl,mul_pow,Real.sq_sqrt (by norm_num)]
  apply le_antisymm
  · let u := fit C y r
    have a := pow_le_pow_left₀ (norm_nonneg _) (feasible C y r r0) 2
    have hu : ‖(optimal u).val‖ ≤ R := by
      have e := optimal_price u
      change ‖u‖ ^ 2 ≤ r ^ 2 at a
      nlinarith
    have b := least D y R (optimal u) hu
    change value D y R ≤ ‖C (back (optimal u).val) - y‖ at b
    rw [realizes] at b
    exact b
  let x := fit D y R
  have a : ‖x.val‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (feasible D y R hr) 2
  have b : ‖back x.val‖ ≤ r := by
    nlinarith [kernel_price x,sq_nonneg ‖(2 : ℝ) • x.val.snd.fst - x.val.snd.snd‖]
  exact least C y r _ b

open Filter
open scoped Topology

omit [FiniteDimensional ℝ U] in
/-- No weak improvement is possible when the weak map kills the strong kernel. -/
theorem silent_limit {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (D : X →ₗ[ℝ] U) (E : X →ₗ[ℝ] Z)
    (silent : ∀ x, D x = 0 → E x = 0) (hr : 0 < R) :
    Tendsto (fun t => value (stack D E t)
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 ‖y‖) := by
  have h := stack_limit D E (WithLp.toLp 2 ((0 : U),y)) hr
  have e : cut E (ker D) = 0 := LinearMap.ext fun x => silent x.val (mem_ker.mp x.property)
  rw [stack_zero _ _ _ hr.le,e] at h
  simpa only [value,LinearMap.zero_apply,zero_sub,norm_neg] using h

/-- Evaluate a budget after restricting to legal assignments with their inherited metric. -/
def tiedPrice {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (D : X →ₗ[ℝ] Y) (S : Submodule ℝ X) := value (cut D S)

omit [FiniteDimensional ℝ U] in
/-- A weak map silent on the restricted kernel leaves the whole weak target residual. -/
theorem silent_cut {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (D : X →ₗ[ℝ] U) (E : X →ₗ[ℝ] Z) (S : Submodule ℝ X)
    (silent : ∀ x : S, D x.val = 0 → E x.val = 0) (hr : 0 < R) :
    Tendsto (fun t => tiedPrice (stack D E t) S
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 ‖y‖) :=
  silent_limit y (cut D S) (cut E S) silent hr

/-- For free banks the least norm calculation enlarges the effective radius by the square root of
3/2. The limiting price is the downstream residual at that radius. -/
theorem free_limit (hr : 0 < R) :
    Tendsto (fun t => value (stack front (C.comp back) t)
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0)
        (𝓝 (value C y (Real.sqrt (3 / 2) * R))) := by
  have h := stack_limit front (C.comp back) (WithLp.toLp 2 ((0 : U),y)) hr
  rw [stack_zero _ _ _ hr.le,free _ _ hr.le] at h
  exact h

/-- The outer equality tie eliminates weak corrections on the kernel of the front. The limiting
distance is the entire norm of the weak target, even though the front range was unchanged. -/
theorem tied_limit (hr : 0 < R) :
    Tendsto (fun t => tiedPrice (stack front (C.comp back) t) (shared U)
      (WithLp.toLp 2 ((0 : U),y)) (R / |t|)) (𝓝[≠] 0) (𝓝 ‖y‖) := by
  exact silent_cut (X := Slots U) y (front (U := U)) (C.comp back) (shared U) (fun x hx => by
    change C (back x.val) = 0
    rw [cancel,hx,map_zero]) hr

/-- For a unit target the free bank first attains zero residual at radius equal to the square
root of 2/3. This comparison uses the actual input norm on the front kernel. -/
theorem calibration (u : U) (hu : ‖u‖ = 1) (hr : 0 ≤ R) :
    value (cut back (ker (front (U := U)))) u R = 0 ↔ Real.sqrt (2 / 3) ≤ R := by
  have e := free (LinearMap.id : U →ₗ[ℝ] U) u hr
  change value (cut (back (U := U)) (ker front)) u R = _ at e
  rw [e,vanishes _ _ _ (by positivity)]
  simp only [id_apply,exists_eq_right,hu]
  rw [← sq_le_sq₀ (by norm_num) (by positivity),mul_pow,Real.sq_sqrt (by norm_num),
    ← sq_le_sq₀ (by positivity) hr,Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> nlinarith

end Incidence.GainBanks
