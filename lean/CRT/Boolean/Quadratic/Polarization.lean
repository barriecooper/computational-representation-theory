module

public import CRT.Boolean.Quadratic.Scalar

/-!
# Recovering quadratic classes

Taking the strict upper triangle in a chosen basis gives a section of
polarization. The section depends on the basis, its class does not.
-/

@[expose] public section

namespace Incidence.BooleanQuadratic

open Module
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Equal polar tables characterize functions differing by a free affine correction. -/
theorem modulo_affine (f g : V → F) : pol f = pol g ↔
    ∃ l : Dual F V, ∃ c : F, ∀ x, f x - g x = l x + c := by
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    obtain ⟨l,e⟩ := affine_parts h
    exact ⟨l,_,e⟩
  rintro ⟨l,c,h⟩
  rw [show f-g = ⇑l + fun _ => c from funext h, map_add, affine_of_linear, const_pol, add_zero]

/-- Translation disappears and the linear part acts by pullback,
including for a noninjective input substitution. -/
theorem pullback {q : V → F} (h : Quad q) (a : V) (T : W →ₗ[F] V) (x y : W) :
    pol (fun w => q (T w + a)) x y = pol q (T x) (T y) := by
  have e := congrFun (congrFun (h a) (T x)) (T y)
  have t : pol (fun w => q (T w + a)) x y + pol q (T x) (T y) = 0 := by
    simp only [pol, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zero, zero_add]
    simp only [pol, LinearMap.coe_mk, AddHom.coe_mk, diff, zero_add, Pi.zero_apply] at e
    rw [← e]
    abel
  exact (show ∀ u v : F, u+v = 0 → u = v by decide) _ _ t

/-- All alternating binary forms arise, including degenerate ones. -/
theorem realize [FiniteDimensional F V] (B : V →ₗ[F] Dual F V) (alt : ∀ x, B x x = 0) :
    ∃ q : V → F, Quad q ∧ ∀ x y, pol q x y = B x y := by
  let b := Module.finBasis F V
  let a := fun i j => if i < j then B (b i) (b j) else 0
  have sym (x y : V) : B x y = B y x := by
    have h := alt (x+y)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, alt, alt, zero_add, add_zero] at h
    exact (show ∀ u v : F, u+v = 0 → u = v by decide) _ _ h
  have split (i j) : a i j + a j i = B (b i) (b j) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [a,h,not_lt.mpr h.le]
    · simp [a,alt]
    · simp [a,h,not_lt.mpr h.le,sym (b j) (b i)]
  let T := fun x y : V => ∑ i, ∑ j, b.repr x i * b.repr y j * a i j
  have recover (x y : V) : T x y + T y x = B x y := by
    unfold T
    conv_lhs => rhs; rw [Finset.sum_comm]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y, map_sum B, LinearMap.sum_apply]
    simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (b.repr y j), ← mul_add, split, mul_assoc, mul_left_comm (b.repr x i)]
  let q := fun x : V => T x x
  have e (x y : V) : pol q x y = B x y := by
    rw [← recover]
    have left (u v w : V) : T (u+v) w = T u w + T v w := by
      simp [T, add_mul, Finset.sum_add_distrib]
    have right (u v w : V) : T u (v+w) = T u v + T u w := by
      simp [T, mul_add, add_mul, Finset.sum_add_distrib]
    change T (x+y) (x+y) + T x x + T y y + T 0 0 = _
    rw [left, right, right, show T 0 0 = 0 by simp [T], add_zero]
    exact (show ∀ a b c d : F, a+b+(c+d)+a+d = b+c by decide) _ _ _ _
  refine ⟨q,(quad_iff q).mpr ?_,e⟩
  intro x y z
  rw [e,e,e,map_add,LinearMap.add_apply]

end Incidence.BooleanQuadratic
