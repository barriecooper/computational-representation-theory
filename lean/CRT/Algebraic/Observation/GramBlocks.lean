module

public import CRT.Algebraic.Observation.SeedStack
public import CRT.Algebraic.Observation.SharpRecovery

/-!
# Positive Gram blocks
Invariant pairings on a simple are scalar. Evaluating at any unit vector
therefore implements the divided Hilbert–Schmidt pairing on copies.
-/

@[expose] public section
noncomputable section
namespace Incidence.Spectrum
open Representation Module
open scoped InnerProductSpace
variable {G S V W : Type} [Group G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {π : Representation ℂ G S} {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

/-- The metric is part of the hypotheses. -/
def MetricAction (p : Representation ℂ G S) :=
  ∀ g x y, ⟪p g x,p g y⟫_ℂ = ⟪x,y⟫_ℂ

/-- Equivariant adjoint in the given metrics. -/
def dagger (a : MetricAction π) (b : MetricAction ρ)
    (f : IntertwiningMap π ρ) : IntertwiningMap ρ π where
  toLinearMap := f.toLinearMap.adjoint
  isIntertwining' g := by
    ext x
    change f.toLinearMap.adjoint (ρ g x) = π g (f.toLinearMap.adjoint x)
    apply ext_inner_left ℂ
    intro y
    rw [← a g⁻¹ y (π g _), inv_self_apply, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, ← b g⁻¹ _ (ρ g x), inv_self_apply]
    exact congrArg (fun v => inner ℂ v x) (IntertwiningMap.isIntertwining π ρ f g⁻¹ y).symm

/-- Schur reduction applies even when the target has no bundled action. -/
theorem scalarEnergy [IsIrreducible π] (a : MetricAction π) (F H : S →ₗ[ℂ] V)
    (e : ∀ g x y, ⟪F (π g x),H (π g y)⟫_ℂ = ⟪F x,H y⟫_ℂ) :
    ∃ c : ℂ, ∀ x y, ⟪F x,H y⟫_ℂ = c * ⟪x,y⟫_ℂ := by
  let t : IntertwiningMap π π :=
    { toLinearMap := F.adjoint.comp H
      isIntertwining' := fun g => by
        ext x
        change F.adjoint (H (π g x)) = π g (F.adjoint (H x))
        apply ext_inner_left ℂ
        intro y
        rw [← a g⁻¹ y (π g _), inv_self_apply, LinearMap.adjoint_inner_right,
          LinearMap.adjoint_inner_right, ← e g⁻¹ y (π g x), inv_self_apply] }
  obtain ⟨c,h⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 t
  refine ⟨c,fun x y => ?_⟩
  have p : F.adjoint (H y) = c • y := DFunLike.congr_fun h.symm y
  rw [← LinearMap.adjoint_inner_right,p,inner_smul_right]

omit [FiniteDimensional ℂ S] in
/-- The Gram block tested on two copies. On the diagonal this is real nonnegative. -/
theorem gramPair (b : MetricAction ρ) (d : MetricAction τ)
    (T : IntertwiningMap ρ τ) (f h : IntertwiningMap π ρ) (u : S) :
    ⟪f u,(((dagger b d T).comp T).comp h) u⟫_ℂ = ⟪T (f u),T (h u)⟫_ℂ :=
  LinearMap.adjoint_inner_right T.toLinearMap _ _

variable [Fintype G]

private def orbit (p : Representation ℂ G S) (l : Dual ℂ S) :
    S →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun x := WithLp.toLp 2 fun g => l (p g⁻¹ x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

private theorem oneSeed [IsIrreducible π] (a : MetricAction π)
    (l : Dual ℂ S) (u : S) (hu : ‖u‖ = 1) :
    (finrank ℂ S : ℝ) * ∑ g : G, ‖l (π g⁻¹ u)‖^2 =
      Fintype.card G * ‖l.adjoint 1‖^2 := by
  obtain ⟨c,h⟩ := scalarEnergy a (orbit π l) (orbit π l) (by
    intro g x y
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
    intro j
    simp [orbit, ← mul_apply_eq_comp, ← map_mul])
  have eq (x : S) (hx : ‖x‖ = 1) : ∑ g : G, ‖l (π g⁻¹ x)‖^2 = c.re := by
    have e := h x x
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hx, ← RCLike.ofReal_pow,
      EuclideanSpace.norm_sq_eq] at e
    simp only [RCLike.ofReal_one, one_pow, mul_one] at e
    rw [← e]
    rfl
  let b := stdOrthonormalBasis ℂ S
  rw [eq u hu]
  calc
    _ = ∑ j, ∑ g : G, ‖l (π g⁻¹ (b j))‖^2 := by
      simp_rw [fun j => eq (b j) (b.orthonormal.norm_eq_one j)]
      simp
    _ = ∑ _g : G, ‖l.adjoint 1‖^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      have z (j) : ‖l (π g⁻¹ (b j))‖ = ‖⟪b j,π g (l.adjoint 1)⟫_ℂ‖ := by
        rw [← a g⁻¹, inv_self_apply,LinearMap.adjoint_inner_right]
        simp [RCLike.inner_apply]
      simp_rw [z]
      rw [b.sum_sq_norm_inner_right]
      have t := a g (l.adjoint 1) (l.adjoint 1)
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at t
      exact_mod_cast t
    _ = _ := by simp

omit [FiniteDimensional ℂ V] in
/-- Exact stack normalization for the sum of all labelled readings. -/
theorem stackEnergy {I : Type} [Fintype I] [IsIrreducible π] (a : MetricAction π)
    (L : I → Dual ℂ V) (f : IntertwiningMap π ρ) (u : S) (hu : ‖u‖ = 1) :
    (finrank ℂ S : ℝ) * ∑ i, ∑ g, ‖(samples ρ L).toLinearMap (f u) i g‖^2 =
      Fintype.card G * ∑ i, ‖(stack π ρ L f i).adjoint 1‖^2 := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← oneSeed a _ u hu]
  simp only [samples_apply, ← IntertwiningMap.isIntertwining π ρ f]
  rfl

end Incidence.Spectrum
