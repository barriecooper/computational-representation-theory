module

public import CRT.Algebraic.Deformation.Lifting.SchurEnergy
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

namespace Incidence.Linearized.OperatorRelation

open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def alternating (p q : V × V) : ℝ := ⟪p.1,q.2⟫ - ⟪p.2,q.1⟫

omit [FiniteDimensional ℝ V] in
theorem graph_lagrangian (A : V →ₗ[ℝ] V) (hA : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫)
    (p : V × V) :
    p.2 = A p.1 ↔ ∀ q : V × V, q.2 = A q.1 → alternating p q = 0 := by
  constructor
  · intro hp q hq
    simp [alternating, hp, hq, hA]
  · intro h
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have he := h (p.2 - A p.1, A (p.2 - A p.1)) rfl
    change ⟪p.1,A (p.2 - A p.1)⟫ - ⟪p.2,p.2 - A p.1⟫ = 0 at he
    rw [hA] at he
    rw [inner_sub_left]
    linarith

/-- The internal state is a reaction in the orthogonal complement. A
lift exists exactly when the imposed parameter satisfies the constraint. -/
def reactionSystem (K : Submodule ℝ V) (B : V →ₗ[ℝ] V) :
    System ℝ Kᗮ Kᗮ V V :=
  ⟨0, Kᗮ.orthogonalProjectionOnto.toLinearMap, Kᗮ.subtype, B⟩

theorem reaction_attains (K : Submodule ℝ V) (B : V →ₗ[ℝ] V) (x f : V) :
    (reactionSystem K B).Attains x f ↔ x ∈ K ∧ f-B x ∈ Kᗮ := by
  have hk : Kᗮ.orthogonalProjectionOnto x = 0 ↔ x ∈ K := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, K.orthogonal_orthogonal]
  constructor
  · rintro ⟨⟨r,hr⟩,he⟩
    change 0 = Kᗮ.orthogonalProjectionOnto x at hr
    change r.val + B x = f at he
    exact ⟨hk.mp hr.symm, by rw [← he, add_sub_cancel_right]; exact r.property⟩
  · intro ⟨hx,hf⟩
    refine ⟨⟨⟨f-B x,hf⟩,(hk.mpr hx).symm⟩, ?_⟩
    exact sub_add_cancel _ _

theorem reaction_lagrangian (K : Submodule ℝ V) (B : V →ₗ[ℝ] V)
    (hB : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫) (p : V × V) :
    (reactionSystem K B).Attains p.1 p.2 ↔
      ∀ q : V × V, (reactionSystem K B).Attains q.1 q.2 → alternating p q = 0 := by
  simp only [reaction_attains]
  constructor
  · intro ⟨hp,hr⟩ q ⟨hq,hs⟩
    have h₁ := (K.mem_orthogonal _).mp hs _ hp
    have h₂ := (K.mem_orthogonal _).mp hr _ hq
    rw [inner_sub_right] at h₁ h₂
    rw [real_inner_comm p.2 q.1, real_inner_comm (B p.1) q.1] at h₂
    unfold alternating
    rw [hB p.1 q.1] at h₁
    linarith
  · intro h
    have hx : p.1 ∈ K := by
      rw [← K.orthogonal_orthogonal]
      apply (Kᗮ.mem_orthogonal _).mpr
      intro r hr
      have he := h (0,r) ⟨K.zero_mem, by simpa using hr⟩
      simpa [alternating, real_inner_comm r p.1] using he
    refine ⟨hx, (K.mem_orthogonal _).mpr ?_⟩
    intro y hy
    have he := h (y,B y) ⟨hy, by simp⟩
    change ⟪p.1,B y⟫ - ⟪p.2,y⟫ = 0 at he
    rw [hB, real_inner_comm y (B p.1), real_inner_comm y p.2] at he
    rw [inner_sub_right]
    linarith

/-- A positive normal equation provides the graph chart on the entire
fixed state-force ambient space. -/
def normalMap (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  LinearMap.id + (LinearMap.adjoint A).comp A

theorem normalMap_energy (A : V →ₗ[ℝ] V) (x : V) :
    ⟪x, normalMap A x⟫ = ‖x‖^2 + ‖A x‖^2 := by
  change ⟪x,x + LinearMap.adjoint A (A x)⟫ = _
  rw [inner_add_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

def normalEquiv (A : V →ₗ[ℝ] V) : V ≃ₗ[ℝ] V := by
  have hi : Function.Injective (normalMap A) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h := normalMap_energy A x
    rw [LinearMap.mem_ker.mp hx, inner_zero_right] at h
    exact norm_eq_zero.mp (by nlinarith only [h, sq_nonneg ‖A x‖])
  exact LinearEquiv.ofBijective _ ⟨hi, LinearMap.surjective_of_injective hi⟩

def graphProjection (A : V →ₗ[ℝ] V) (p : V × V) : V × V :=
  let x := (normalEquiv A).symm (p.1 + LinearMap.adjoint A p.2)
  (x,A x)

theorem projection_on_graph (A : V →ₗ[ℝ] V) (p : V × V) :
    (graphProjection A p).2 = A (graphProjection A p).1 := rfl

theorem projection_normal (A : V →ₗ[ℝ] V) (p : V × V) :
    normalMap A (graphProjection A p).1 = p.1 + LinearMap.adjoint A p.2 :=
  (normalEquiv A).apply_symm_apply _

theorem projection_fixes (A : V →ₗ[ℝ] V) (x : V) : graphProjection A (x,A x) = (x,A x) := by
  change ((normalEquiv A).symm (normalEquiv A x), A ((normalEquiv A).symm (normalEquiv A x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem projection_idempotent (A : V →ₗ[ℝ] V) (p : V × V) :
    graphProjection A (graphProjection A p) = graphProjection A p :=
  projection_fixes A (graphProjection A p).1

theorem projection_orthogonal (A : V →ₗ[ℝ] V) (p : V × V) (y : V) :
    ⟪p.1 - (graphProjection A p).1, y⟫ +
      ⟪p.2 - (graphProjection A p).2, A y⟫ = 0 := by
  let x := (graphProjection A p).1
  have he : x + LinearMap.adjoint A (A x) = p.1 + LinearMap.adjoint A p.2 :=
    projection_normal A p
  change ⟪p.1-x,y⟫ + ⟪p.2-A x,A y⟫ = 0
  rw [← LinearMap.adjoint_inner_left, map_sub, ← inner_add_left]
  have hz : p.1 - x + (LinearMap.adjoint A p.2 - LinearMap.adjoint A (A x)) = 0 := by
    calc
      _ = p.1 + LinearMap.adjoint A p.2 - (x + LinearMap.adjoint A (A x)) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  rw [hz, inner_zero_left]

end

end Incidence.Linearized.OperatorRelation
