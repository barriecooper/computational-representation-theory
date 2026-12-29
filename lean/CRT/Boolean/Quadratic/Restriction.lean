module

public import CRT.Boolean.Quadratic.Programs

/-! # Affine restriction and common isotropic subspaces of unrestricted traces. -/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module Submodule
variable {V : Type} [AddCommGroup V] [Module F V]

/-- The simultaneous vanishing condition defining binary isotropic points. -/
def Isotropic (S : Space V) (U : Submodule F V) :=
  ∀ B ∈ S, ∀ x ∈ U, ∀ y ∈ U, B x y = 0

/-- On an isotropic subspace a wire is affine. Subtracting the value at zero gives its linear part. -/
theorem linear_part (U : Submodule F V) (f : V → F)
    (h : ∀ x ∈ U, ∀ y ∈ U, pol f x y = 0) :
    ∃ l : U →ₗ[F] F, ∀ x : U, l x = f x + f 0 := by
  have add (x y : U) : f (↑(x+y) : V) + f 0 = (f x + f 0) + (f y + f 0) :=
    (show ∀ a b c d : F, a+b+c+d = 0 → a+d = (b+d)+(c+d) by decide)
      _ _ _ _ (h x x.property y y.property)
  refine ⟨⟨⟨fun x => f x + f 0, add⟩, ?_⟩, fun _ => rfl⟩
  intro c x
  rcases (show ∀ u : F, u = 0 ∨ u = 1 by decide) c with rfl | rfl
  · change f (↑((0 : F) • x) : V) + f 0 = (0 : F) • (f x + f 0)
    simp [CharTwo.add_self_eq_zero]
  · change f (↑((1 : F) • x) : V) + f 0 = (1 : F) • (f x + f 0)
    simp

variable [FiniteDimensional F V]

/-- Restrict the left operand to the level through zero. A constant
operand costs no dimension because the kernel is then the whole space. -/
theorem restrict_gate {S : Space V} {U : Submodule F V} (h : Isotropic S U)
    (f g : V → F) (hf : pol f ∈ S) (hg : pol g ∈ S) :
    ∃ W : Submodule F V, W ≤ U ∧ finrank F U ≤ finrank F W + 1 ∧
      Isotropic (push S (f*g)) W := by
  obtain ⟨l,hl⟩ := linear_part U f (h _ hf)
  let W := (LinearMap.ker l).map U.subtype
  have sub : W ≤ U := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact u.property
  have level (x : V) (hx : x ∈ W) : f x = f 0 := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    have e := LinearMap.mem_ker.mp hu
    rw [hl] at e
    exact (show ∀ a b : F, a+b = 0 → a = b by decide) _ _ e
  refine ⟨W,sub,?_,?_⟩
  · have d := l.finrank_range_add_finrank_ker
    have r := l.range.finrank_le
    rw [Module.finrank_self] at r
    have k : finrank F (LinearMap.ker l) = finrank F W :=
      (equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq
    omega
  intro B hB x hx y hy
  obtain ⟨C,hC,D,hD,rfl⟩ := mem_sup.mp hB
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hD
  have e : pol (f*g) x y = f 0 * pol g x y := by
    simp only [pol, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
      level _ (W.add_mem hx hy), level x hx, level y hy, mul_add]
  simp only [Pi.add_apply, Pi.smul_apply, h _ hC x (sub hx) y (sub hy), e,
    h _ hg x (sub hx) y (sub hy), mul_zero, smul_zero, add_zero]

/-- Every register and free readout is affine on one common subspace.
There is no degree hypothesis anywhere in the induction. -/
theorem Trace.restrict {s b} {S : Space V} (t : Trace b s S) :
    ∃ U : Submodule F V, finrank F V ≤ finrank F U + s ∧ Isotropic S U := by
  induction t with
  | nil =>
    refine ⟨⊤, by simp, ?_⟩
    intro B hB
    rw [show B = 0 from hB]
    simp
  | gate _ f g hf hg _ ih =>
    obtain ⟨U,d,h⟩ := ih
    obtain ⟨W,_,e,k⟩ := restrict_gate h f g hf hg
    exact ⟨W,by omega,k⟩

end Incidence.BooleanQuadratic
