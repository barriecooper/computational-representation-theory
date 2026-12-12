module

public import CRT.Algebraic.Deformation.Lifting.Framed
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Incidence.Linearized.Schur

open scoped RealInnerProductSpace

noncomputable section

variable {P V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The boundary and internal force equations share the cross term through its adjoint. -/
def energy (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) (p : P) (v : V) : ℝ :=
  ⟪p, A p + B v⟫ + ⟪v, LinearMap.adjoint B p + C v⟫

def system (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V) : System ℝ V V P P :=
  ⟨C, -LinearMap.adjoint B, B, A⟩

def extension (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) : P →ₗ[ℝ] V :=
  C.symm.toLinearMap.comp (-LinearMap.adjoint B)

def effective (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) : P →ₗ[ℝ] P :=
  A + B.comp (extension B C)

theorem extension_equation (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) (p : P) :
    C (extension B C p) = -LinearMap.adjoint B p := C.apply_symm_apply _

def harmonicLift (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) (p : P) :
    (system A B C.toLinearMap).Lift p :=
  ⟨extension B C p, extension_equation B C p⟩

theorem effective_is_eliminate (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) :
    effective A B C = (system A B C.toLinearMap).eliminate C := rfl

theorem attains_iff (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V) (p f : P) :
    (system A B C.toLinearMap).Attains p f ↔ f = effective A B C p := by
  have hr (v : (system A B C.toLinearMap).Lift p) :
      effective A B C p = B v.val + A p :=
    (system A B C.toLinearMap).eliminate_eq C rfl p v
  exact ⟨fun ⟨v,h⟩ => h.symm.trans (hr v).symm,
    fun h => ⟨harmonicLift A B C p, (hr _).symm.trans h.symm⟩⟩

/-- Any compatible stationary internal state gives the completed square,
including when the internal block has a kernel. -/
theorem stationary_square (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (hC : ∀ x y : V, ⟪x, C y⟫ = ⟪C x, y⟫) (p : P) (u v : V)
    (hu : C u = -LinearMap.adjoint B p) :
    energy A B C p v = ⟪p, A p + B u⟫ + ⟪v-u, C (v-u)⟫ := by
  have hcross : ⟪p, B v⟫ = ⟪v, LinearMap.adjoint B p⟫ := by
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  change ⟪p, A p + B v⟫ + ⟪v, LinearMap.adjoint B p + C v⟫ =
    ⟪p, A p + B u⟫ + ⟪v-u, C (v-u)⟫
  have huv : ⟪u, C v⟫ = -⟪v, LinearMap.adjoint B p⟫ := by
    rw [hC, hu, inner_neg_left, real_inner_comm (LinearMap.adjoint B p) v]
  have huu : ⟪u, -LinearMap.adjoint B p⟫ = -⟪p, B u⟫ := by
    rw [inner_neg_right, LinearMap.adjoint_inner_right B, real_inner_comm]
  rw [inner_add_right, inner_add_right, inner_add_right, map_sub,
    inner_sub_left, inner_sub_right, inner_sub_right, hu, inner_neg_right, huv, huu, hcross]
  ring

theorem complete_square (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V)
    (hC : ∀ x y : V, ⟪x, C y⟫ = ⟪C x, y⟫) (p : P) (v : V) :
    energy A B C.toLinearMap p v =
      ⟪p, effective A B C p⟫ + ⟪v - extension B C p, C (v - extension B C p)⟫ :=
  stationary_square A B C.toLinearMap hC p (extension B C p) v (extension_equation B C p)

theorem effective_symmetric (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V)
    (hA : ∀ x y : P, ⟪x, A y⟫ = ⟪A x, y⟫)
    (hC : ∀ x y : V, ⟪x, C y⟫ = ⟪C x, y⟫) (p q : P) :
    ⟪p, effective A B C q⟫ = ⟪effective A B C p, q⟫ := by
  let u := extension B C p
  let v := extension B C q
  have hu : C u = -LinearMap.adjoint B p := extension_equation B C p
  have hv : C v = -LinearMap.adjoint B q := extension_equation B C q
  change ⟪p, A q + B v⟫ = ⟪A p + B u, q⟫
  rw [inner_add_right, inner_add_left, hA, ← LinearMap.adjoint_inner_left B v p,
    ← LinearMap.adjoint_inner_right B u q]
  have he := hC u v
  rw [hu, hv, inner_neg_left, inner_neg_right] at he
  linarith

theorem minimum_energy (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V)
    (hC : ∀ x y : V, ⟪x, C y⟫ = ⟪C x, y⟫)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪v, C v⟫) (p : P) (v : V) :
    ⟪p, effective A B C p⟫ ≤ energy A B C.toLinearMap p v ∧
      (energy A B C.toLinearMap p v = ⟪p, effective A B C p⟫ ↔ v = extension B C p) := by
  rw [complete_square A B C hC]
  by_cases h : v = extension B C p
  · simp [h]
  · have hh := hp _ (sub_ne_zero.mpr h)
    exact ⟨le_add_of_nonneg_right hh.le, iff_of_false (by linarith) h⟩

/-- An internal positive-definiteness hypothesis supplies the inverse used by
the harmonic extension. -/
def internalEquiv (C : V →ₗ[ℝ] V) (h : ∀ v, v ≠ 0 → 0 < ⟪v, C v⟫) : V ≃ₗ[ℝ] V := by
  have hi : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hn
    have hh := h v hn
    rw [LinearMap.mem_ker.mp hv, inner_zero_right] at hh
    exact (lt_irrefl 0) hh
  exact LinearEquiv.ofBijective C ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem effective_nonnegative (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V ≃ₗ[ℝ] V)
    (hC : ∀ x y : V, ⟪x,C y⟫ = ⟪C x,y⟫)
    (h : ∀ p v, 0 ≤ energy A B C.toLinearMap p v) (p : P) :
    0 ≤ ⟪p,effective A B C p⟫ := by
  have he := h p (extension B C p)
  rwa [complete_square A B C hC, sub_self, inner_zero_left, add_zero] at he

/-- A singular internal equation admits precisely the compatible boundary
forcings. The remaining output ambiguity is the image of its actual kernel. -/
theorem singular_compatibility (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (p : P) :
    Nonempty ((system A B C).Lift p) ↔ -LinearMap.adjoint B p ∈ LinearMap.range C := by
  constructor
  · rintro ⟨⟨v,hv⟩⟩
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨v,hv⟩⟩

theorem singular_output_unique (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P) (C : V →ₗ[ℝ] V)
    (h : ∀ v ∈ C.ker, B v = 0) (p f g : P)
    (hf : (system A B C).Attains p f) (hg : (system A B C).Attains p g) : f = g := by
  obtain ⟨⟨v,hv⟩,hv'⟩ := hf
  obtain ⟨⟨u,hu⟩,hu'⟩ := hg
  have hm : v-u ∈ C.ker := by
    apply LinearMap.mem_ker.mpr
    change C v = -LinearMap.adjoint B p at hv
    change C u = -LinearMap.adjoint B p at hu
    rw [map_sub, hv, hu, sub_self]
  have he := h _ hm
  rw [map_sub] at he
  change B v + A p = f at hv'
  change B u + A p = g at hu'
  rw [← hv', ← hu', sub_eq_zero.mp he]

theorem nonnegative_kills_internal_kernel (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (h : ∀ p v, 0 ≤ energy A B C p v) :
    ∀ v ∈ C.ker, B v = 0 := by
  intro v hv
  by_contra hn
  let p := B v
  let k := ⟪p,B v⟫
  have hk : 0 < k := by
    change 0 < ⟪B v,B v⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  let t := -(⟪p,A p⟫+1)/(2*k)
  have ht : t*(2*k) = -(⟪p,A p⟫+1) := div_mul_cancel₀ _ (by positivity)
  have hh := h p (t • v)
  unfold energy at hh
  rw [map_smul, map_smul, LinearMap.mem_ker.mp hv, smul_zero, add_zero, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_right,
    real_inner_comm (B v) p] at hh
  change 0 ≤ ⟪p,A p⟫ + t*k + t*k at hh
  linarith

/-- For a nonnegative block form, singular internal states may remain
ambiguous, but every boundary parameter attains a unique force. -/
theorem nonnegative_attains_unique (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (hC : C.IsSymmetric) (h : ∀ p v, 0 ≤ energy A B C p v)
    (p : P) : ∃! f, (system A B C).Attains p f := by
  have hk := nonnegative_kills_internal_kernel A B C h
  have hf : -LinearMap.adjoint B p ∈ C.range := by
    rw [← hC.adjoint_eq, ← LinearMap.orthogonal_ker]
    apply (C.ker.mem_orthogonal _).mpr
    intro v hv
    rw [inner_neg_right, LinearMap.adjoint_inner_right, hk v hv, inner_zero_left, neg_zero]
  obtain ⟨u⟩ := (singular_compatibility A B C p).mpr hf
  refine ⟨B u.val+A p, ⟨u,rfl⟩, fun g hg => ?_⟩
  exact singular_output_unique A B C hk p g _ hg ⟨u,rfl⟩

theorem stationary_minimum (A : P →ₗ[ℝ] P) (B : V →ₗ[ℝ] P)
    (C : V →ₗ[ℝ] V) (hC : ∀ x y : V, ⟪x,C y⟫ = ⟪C x,y⟫)
    (h : ∀ v, 0 ≤ ⟪v,C v⟫) (p : P) (u : (system A B C).Lift p) (v : V) :
    energy A B C p u.val ≤ energy A B C p v := by
  rw [stationary_square A B C hC p u.val u.val u.property, sub_self, inner_zero_left, add_zero,
    stationary_square A B C hC p u.val v u.property]
  exact le_add_of_nonneg_right (h _)


end

end Incidence.Linearized.Schur
