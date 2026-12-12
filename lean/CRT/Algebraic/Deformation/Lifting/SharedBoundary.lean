module

public import CRT.Algebraic.Deformation.Lifting.SingularSchur
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {P Q V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def externalBlocks (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q) :
    WithLp 2 (P × Q) →ₗ[ℝ] WithLp 2 (P × Q) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((A.prodMap D).comp (WithLp.linearEquiv 2 ℝ _).toLinearMap)

def interfaceBlocks (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) : V →ₗ[ℝ] WithLp 2 (P × Q) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (B.prod E)

theorem interface_adjoint (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (p : P) (q : Q) :
    LinearMap.adjoint (interfaceBlocks B E) (WithLp.toLp 2 (p,q)) =
      LinearMap.adjoint B p + LinearMap.adjoint E q := by
  let u := LinearMap.adjoint (interfaceBlocks B E) (WithLp.toLp 2 (p,q))
  let v := LinearMap.adjoint B p + LinearMap.adjoint E q
  have h (x : V) : ⟪x,u⟫ = ⟪x,v⟫ := by
    dsimp [u,v]
    rw [LinearMap.adjoint_inner_right, WithLp.prod_inner_apply,inner_add_right,
      LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right]
    rfl
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪u-v,u-v⟫ = 0
  rw [inner_sub_right,h,sub_self]

/-- The shared state has a single lift variable. Its two internal
forces sum to zero, while both external forces are retained. -/
theorem shared_attains (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (p : P) (q : Q) (f : P) (g : Q) :
    (system (externalBlocks A D) (interfaceBlocks B E) (C+F)).Attains
      (WithLp.toLp 2 (p,q)) (WithLp.toLp 2 (f,g)) ↔
      ∃ v, (LinearMap.adjoint B p+C v)+(LinearMap.adjoint E q+F v) = 0 ∧
        B v+A p = f ∧ E v+D q = g := by
  have he (v : V) : (C+F) v = -LinearMap.adjoint (interfaceBlocks B E) (WithLp.toLp 2 (p,q)) ↔
      (LinearMap.adjoint B p+C v)+(LinearMap.adjoint E q+F v) = 0 := by
    rw [interface_adjoint]
    change C v+F v = -(LinearMap.adjoint B p+LinearMap.adjoint E q) ↔ _
    have hr : (LinearMap.adjoint B p + C v) + (LinearMap.adjoint E q + F v) =
        (C v + F v) + (LinearMap.adjoint B p + LinearMap.adjoint E q) := by abel
    rw [hr, eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨⟨v,hv⟩,ho⟩
    exact ⟨v,(he v).mp hv,congrArg WithLp.fst ho,congrArg WithLp.snd ho⟩
  · rintro ⟨v,hv,hf,hg⟩
    refine ⟨⟨v,(he v).mpr hv⟩,?_⟩
    apply (WithLp.equiv 2 (P × Q)).injective
    exact Prod.ext hf hg

theorem shared_energy (A : P →ₗ[ℝ] P) (D : Q →ₗ[ℝ] Q)
    (B : V →ₗ[ℝ] P) (E : V →ₗ[ℝ] Q) (C F : V →ₗ[ℝ] V)
    (p : P) (q : Q) (v : V) :
    energy (externalBlocks A D) (interfaceBlocks B E) (C+F) (WithLp.toLp 2 (p,q)) v =
      energy A B C p v + energy D E F q v := by
  unfold energy
  rw [interface_adjoint,WithLp.prod_inner_apply]
  change ⟪p,A p+B v⟫ + ⟪q,D q+E v⟫ +
    ⟪v,(LinearMap.adjoint B p+LinearMap.adjoint E q)+(C v+F v)⟫ = _
  simp only [inner_add_right]
  ring

end

end Incidence.Linearized.Schur
