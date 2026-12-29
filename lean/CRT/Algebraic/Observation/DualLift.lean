module

public import CRT.Algebraic.Observation.ConeDual

/-!
# A test vector from a dual energy budget

When the certificate dominates a rank-one reading, solve a regularized
normal equation. The output of `dualLift` has a simultaneous budget on
the lift and its error, even for a singular or ill-conditioned operator.
-/

@[expose] public section
noncomputable section
namespace Incidence.Guard
open LinearMap Module
open scoped InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V] {F : V →ₗ[ℝ] V} {G H : ℝ}

/-- Lift a reading v through the self-adjoint response, allowing an error.
Both weights must be positive. Rounding a certificate up is allowed. -/
theorem dualLift (sym : ∀ x y, ⟪F x,y⟫_ℝ = ⟪x,F y⟫_ℝ)
    (g : 0 < G) (h : 0 < H) (v : V)
    (bound : ∀ y, ⟪v,y⟫_ℝ^2 ≤ G*‖F y‖^2 + H*‖y‖^2) :
    ∃ x e, F x + e = v ∧ H*‖x‖^2 + G*‖e‖^2 ≤ G*H := by
  let B : V →ₗ[ℝ] V := G • (F.comp F) + H • LinearMap.id
  have eval (y) : B y = G • F (F y) + H • y := rfl
  have test (y) : ⟪B y,y⟫_ℝ = G*‖F y‖^2 + H*‖y‖^2 := by
    rw [eval,inner_add_left,real_inner_smul_left,real_inner_smul_left,sym,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have inj : Function.Injective B := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro y z
    have eq := test y
    rw [z,inner_zero_left] at eq
    by_contra nz
    linarith [mul_nonneg g.le (sq_nonneg ‖F y‖),mul_pos h (sq_pos_of_pos (norm_pos_iff.mpr nz))]
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective inj v
  have a := bound y
  rw [test] at a
  have z : G*‖F y‖^2 + H*‖y‖^2 ≤ 1 := by nlinarith
  refine ⟨G • F y,H • y,by rw [map_smul,eval],?_⟩
  rw [norm_smul,norm_smul,Real.norm_of_nonneg g.le,Real.norm_of_nonneg h.le]
  linear_combination G*H*z

end Incidence.Guard
