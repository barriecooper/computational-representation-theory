module

public import CRT.Algebraic.Feedback.Affine
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Feasibility and visible variation at singular feedback

First test the forcing class. When it vanishes, choose a base solution
and use `fibreEquivKernel` to parametrise all other solutions. Applying
the readout to these displacements separates fixed observations from
recoverable state. No canonical solution is assumed.
-/

@[expose] public section

namespace Incidence.AffineFeedback

open Matrix

section Fibres

variable {R V W Y : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup Y] [Module R Y]

/-- States satisfying one prescribed linear equation, possibly none. -/
def Fibre (L : V →ₗ[R] W) (b : W) := {z : V // L z = b}

/-- A reference state exists exactly for forcing in the image. -/
theorem fibre_nonempty_iff (L : V →ₗ[R] W) (b : W) :
    Nonempty (Fibre L b) ↔ b ∈ LinearMap.range L :=
  ⟨fun ⟨z⟩ => ⟨z.val, z.property⟩, fun ⟨z, hz⟩ => ⟨⟨z, hz⟩⟩⟩

/-- The obstruction remaining after quotienting out feasible forcings. -/
def forcingClass (L : V →ₗ[R] W) (b : W) : W ⧸ LinearMap.range L :=
  Submodule.Quotient.mk b

/-- The obstruction vanishes precisely on nonempty fibres. -/
theorem forcingClass_eq_zero_iff (L : V →ₗ[R] W) (b : W) :
    forcingClass L b = 0 ↔ Nonempty (Fibre L b) :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range L)).trans (fibre_nonempty_iff L b).symm

/-- Relative to a supplied solution, every other solution has a unique kernel
displacement. A change of base solution translates the displacement. -/
def fibreEquivKernel (L : V →ₗ[R] W) {b : W} (base : Fibre L b) :
    Fibre L b ≃ LinearMap.ker L where
  toFun z := ⟨z.val - base.val, by
    rw [LinearMap.mem_ker, map_sub, z.property, base.property, sub_self]⟩
  invFun k := ⟨base.val + k.val, by
    rw [map_add, base.property, LinearMap.mem_ker.mp k.property, add_zero]⟩
  left_inv z := Subtype.ext (by dsimp; abel)
  right_inv k := Subtype.ext (by dsimp; abel)

/-- Relative to any solution, reachable outputs vary by the image of kernel displacements. -/
theorem attainable_iff (L : V →ₗ[R] W) (C : V →ₗ[R] Y) {b : W}
    (base : Fibre L b) (direct output : Y) :
    (∃ z : Fibre L b, C z.val + direct = output) ↔
      output - (C base.val + direct) ∈ LinearMap.range (C.comp (LinearMap.ker L).subtype) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fibreEquivKernel L base z, ?_⟩
    change C (z.val - base.val) = _
    rw [map_sub]
    abel
  · rintro ⟨k, hk⟩
    refine ⟨(fibreEquivKernel L base).symm k, ?_⟩
    change C k.val = _ at hk
    change C (base.val + k.val) + direct = output
    rw [map_add, hk]
    abel

/-- On a nonempty fibre, the readout is fixed precisely when it kills every displacement. -/
theorem constant_readout_iff (L : V →ₗ[R] W) (C : V →ₗ[R] Y) {b : W}
    (base : Fibre L b) :
    (∀ z : Fibre L b, C z.val = C base.val) ↔ LinearMap.ker L ≤ LinearMap.ker C := by
  constructor
  · intro h k hk
    have he := h ((fibreEquivKernel L base).symm ⟨k, hk⟩)
    change C (base.val + k) = _ at he
    rw [map_add] at he
    exact LinearMap.mem_ker.mpr (add_left_cancel (he.trans (add_zero _).symm))
  · intro h z
    have he := LinearMap.mem_ker.mp (h (fibreEquivKernel L base z).property)
    change C (z.val - base.val) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact he

end Fibres

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Stationary forcing is the difference between a state and its next homogeneous state. -/
def residual (A : Matrix ι ι R) : (ι → R) →ₗ[R] (ι → R) :=
  (1 - A).mulVecLin

/-- An equilibrium is exactly a solution of the residual equation. -/
theorem equilibrium_iff_fibre (A : Matrix ι ι R) (z b : ι → R) :
    z = A *ᵥ z + b ↔ residual A z = b :=
  equilibrium_iff_residual A z b

end Incidence.AffineFeedback
