module

public import CRT.Algebraic.Deformation.Lifting.WeakRows

/-! # Predict the whole budget curve from the strong kernel -/

@[expose] public section
noncomputable section
namespace Incidence.Budget
open LinearMap Linearized Relative Filter
open scoped Topology InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  (D : X →ₗ[ℝ] Y) (E : X →ₗ[ℝ] Z)

theorem stack_price (s : Y) (w : Z) {R : ℝ} (hR : 0 ≤ R) :
    curve (rows D 0) (rows 0 E) (WithLp.toLp 2 (s,w)) R ^ 2 =
      ‖(range D)ᗮ.starProjection s‖ ^ 2 + value (cut E (ker D)) w R ^ 2 := by
  let K := ker (rows D (0 : X →ₗ[ℝ] Z))
  let F := velocity (rows D (0 : X →ₗ[ℝ] Z)) (rows 0 E)
  let p := (range (rows D (0 : X →ₗ[ℝ] Z)))ᗮ.starProjection (WithLp.toLp 2 (s,w))
  have eq (x : K) : ‖F x - p‖ ^ 2 =
      ‖(range D)ᗮ.starProjection s‖ ^ 2 + ‖E x.val - w‖ ^ 2 := by
    unfold F p
    rw [normal,residual,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : Y) - (range D)ᗮ.starProjection s‖ ^ 2 + ‖E x.val - w‖ ^ 2 = _
    rw [zero_sub,norm_neg]
  change ‖F (fit F p R) - p‖ ^ 2 = _
  apply le_antisymm
  · let u := fit (cut E (ker D)) w R
    let x : K := ⟨u.val,by unfold K; rw [rows_ker]; exact u.property⟩
    have b := least F p R x (feasible (cut E (ker D)) w R hR)
    exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (eq x)
  · rw [eq]
    let x := fit F p R
    let u : ker D := ⟨x.val,by rw [← rows_ker (Z := Z) D]; exact x.property⟩
    have b := least (cut E (ker D)) w R u (feasible F p R hR)
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) b 2)

theorem stack_zero (w : Z) {R : ℝ} (hR : 0 ≤ R) :
    curve (rows D 0) (rows 0 E) (WithLp.toLp 2 ((0 : Y),w)) R =
      value (cut E (ker D)) w R := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [curve,value] using stack_price D E 0 w hR

end Incidence.Budget
