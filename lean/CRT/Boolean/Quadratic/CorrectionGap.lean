module

public import CRT.Boolean.Quadratic.FiveGap
public import CRT.Algebraic.Deformation.DiagonalCorrection

/-!
# Binary row gaps as diagonal discrepancies

`binary_apply` computes the existing row comparison inside the source
quotient. Compare `five_proper` with `axes` for the limits of spanning.
-/

@[expose] public section
noncomputable section
namespace Incidence.BooleanQuadratic.RowGap
open Correction Module Submodule QuadraticTests
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  (A C : V →ₗ[F] W)

private theorem binary_sub : A-C = A+C := by
  rw [sub_eq_add_neg, show -C = C from neg_eq_of_add_eq_zero_left (twice C)]

/-- Embed the original row gap by way of its common-value comparison. -/
def binaryEquiv :
    (↥(whole A C) ⧸ (separate A C).comap (whole A C).subtype) ≃ₗ[F]
      (diagonal A C).range :=
  (gapEquiv A C).trans ((quotEquivOfEq _ _ (by rw [binary_sub A C])).trans (valueEquiv A C))

/-- Agreement on representatives for any mixed lift. -/
theorem binary_apply (x : whole A C) (y : V) (h : C y = A x) :
    (binaryEquiv A C (Submodule.Quotient.mk x)).val = (A.ker ⊔ C.ker).mkQ (x.val-y) :=
  diagonal_apply A C (restrict A C x) (x := x.val) (y := y) rfl h

/-- A source criterion independent of both target dimensions. -/
theorem agreement (h : A.ker ⊔ C.ker = ⊤) : separate A C = whole A C := by
  apply le_antisymm (inclusion A C)
  intro x hx
  let t : whole A C := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := (show A x ∈ C.range from hx)
  have e : binaryEquiv A C (Submodule.Quotient.mk t) = 0 := by
    apply Subtype.ext
    rw [binary_apply A C t y hy]
    exact (Quotient.mk_eq_zero _).mpr (by rw [h]; trivial)
  exact (Quotient.mk_eq_zero ((separate A C).comap (whole A C).subtype)).mp
    ((LinearEquiv.map_eq_zero_iff _).mp e)

open FiveGap in
/-- The full five-equation witness misses a homogeneous direction. -/
theorem five_proper : (delta Q T).ker ⊔ (mixed Q T s).ker ≠ ⊤ := by
  intro h
  have e := full_gap.2.1
  rw [agreement _ _ h, whole_kernel, finrank_top, FiveGap.dimension] at e
  contradiction

/-- Independent image lines give agreement despite two injective maps
and a proper kernel sum on the same nonzero source. -/
theorem axes :
    let L := LinearMap.inl F F F
    let R := LinearMap.inr F F F
    Function.Injective L ∧ Function.Injective R ∧ L.ker ⊔ R.ker ≠ ⊤ ∧
      L.range ⊓ R.range = ⊥ ∧ separate L R = whole L R := by
  intro L R
  have l : Function.Injective L := fun _ _ e => congrArg Prod.fst e
  have r : Function.Injective R := fun _ _ e => congrArg Prod.snd e
  have dis : L.range ⊓ R.range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨a,rfl⟩,⟨b,e⟩⟩
    have ha : 0 = a := congrArg Prod.fst e
    rw [← ha, map_zero]
    exact zero_mem _
  refine ⟨l,r,?_,dis,(agree L R).mpr ?_⟩
  · rw [LinearMap.ker_eq_bot.mpr l, LinearMap.ker_eq_bot.mpr r, sup_idem]
    exact bot_ne_top
  · exact le_antisymm (image_le L R) (dis ▸ bot_le)

end Incidence.BooleanQuadratic.RowGap
