module

public import CRT.Algebraic.Deformation.Lifting.BudgetedDescent

@[expose] public section

namespace Incidence.Linearized

variable {R X Y Z A B : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The portion of a cochain complex needed to distinguish edge matching
from compatibility on triple overlaps. -/
structure OverlapComplex (R X Y Z : Type*) [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] where
  d₀ : X →ₗ[R] Y
  d₁ : Y →ₗ[R] Z
  square : d₁.comp d₀ = 0

/-- A vertical state-to-target comparison on patches and pair overlaps.
The state complex separately imposes the triple restriction identity. -/
structure HigherDescent (R X Y Z A B : Type*) [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] where
  state : OverlapComplex R X Y Z
  patchTarget : X →ₗ[R] A
  edgeTarget : Y →ₗ[R] B
  targetDifference : A →ₗ[R] B
  commutes : edgeTarget.comp state.d₀ = targetDifference.comp patchTarget

namespace HigherDescent

variable (T : HigherDescent R X Y Z A B)

abbrev LocalLifts := LinearMap.ker (T.targetDifference.comp T.patchTarget)
abbrev Corrections := LinearMap.ker T.patchTarget

/-- Differences of compatible lifts must be both vertical kernel values
and cocycles for the triple restriction. -/
abbrev Cocycles := LinearMap.ker (T.edgeTarget.prod T.state.d₁)

def localTargets : T.LocalLifts →ₗ[R] A := T.patchTarget.comp T.LocalLifts.subtype

def correctionLift : T.Corrections →ₗ[R] T.LocalLifts :=
  T.Corrections.subtype.codRestrict _ fun u => by
    apply LinearMap.mem_ker.mpr
    change T.targetDifference (T.patchTarget u.val) = 0
    rw [LinearMap.mem_ker.mp u.property, map_zero]

def mismatch : T.LocalLifts →ₗ[R] T.Cocycles :=
  (T.state.d₀.comp T.LocalLifts.subtype).codRestrict _ fun x => by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · exact (LinearMap.congr_fun T.commutes x.val).trans (LinearMap.mem_ker.mp x.property)
    · exact LinearMap.congr_fun T.state.square x.val

def boundary : T.Corrections →ₗ[R] T.Cocycles :=
  T.mismatch.comp T.correctionLift

@[simp] theorem localTargets_correction (d : T.Corrections) :
    T.localTargets (T.correctionLift d) = 0 :=
  LinearMap.mem_ker.mp d.property

theorem change_lift {x y : T.LocalLifts} (h : T.localTargets x = T.localTargets y) :
    ∃ d : T.Corrections, y = x + T.correctionLift d := by
  let d : T.Corrections := ⟨y.val - x.val, LinearMap.mem_ker.mpr (by
    rw [map_sub]
    exact sub_eq_zero.mpr h.symm)⟩
  exact ⟨d, Subtype.ext (by change y.val = x.val + (y.val - x.val); abel)⟩

def budgetClass (F : Submodule R T.Corrections) :
    T.LocalLifts →ₗ[R] T.Cocycles ⧸ F.map T.boundary :=
  (F.map T.boundary).mkQ.comp T.mismatch

theorem budgetClass_change_lift (F : Submodule R T.Corrections) (x : T.LocalLifts)
    (d : T.Corrections) :
    T.budgetClass F (x + T.correctionLift d) = T.budgetClass F x ↔
      T.boundary d ∈ F.map T.boundary := by
  rw [map_add]
  have h : T.budgetClass F x + T.budgetClass F (T.correctionLift d) = T.budgetClass F x ↔
      T.budgetClass F (T.correctionLift d) = 0 := by
    constructor
    · intro h
      exact add_left_cancel (h.trans (add_zero _).symm)
    · intro h
      rw [h, add_zero]
  rw [h]
  exact Submodule.Quotient.mk_eq_zero _

theorem budgetClass_zero (F : Submodule R T.Corrections) (x : T.LocalLifts) :
    T.budgetClass F x = 0 ↔
      ∃ d ∈ F, T.mismatch (x - T.correctionLift d) = 0 := by
  change Submodule.Quotient.mk (p := F.map T.boundary) (T.mismatch x) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨d, hd, ?_⟩
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  · rintro ⟨d, hd, he⟩
    refine ⟨d, hd, ?_⟩
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).symm

abbrev Obstruction := T.Cocycles ⧸ LinearMap.range T.boundary

def liftClass : T.LocalLifts →ₗ[R] T.Obstruction :=
  (LinearMap.range T.boundary).mkQ.comp T.mismatch

theorem liftClass_independent {x y : T.LocalLifts} (h : T.localTargets x = T.localTargets y) :
    T.liftClass x = T.liftClass y := by
  obtain ⟨d, rfl⟩ := T.change_lift h
  rw [map_add]
  have hz : T.liftClass (T.correctionLift d) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self T.boundary d)
  rw [hz, add_zero]

noncomputable def connecting : LinearMap.range T.localTargets →ₗ[R] T.Obstruction :=
  ((LinearMap.ker T.localTargets).liftQ T.liftClass (fun x hx => by
    have h := T.liftClass_independent (x := x) (y := 0)
      ((LinearMap.mem_ker.mp hx).trans (map_zero T.localTargets).symm)
    exact h.trans (map_zero T.liftClass))).comp T.localTargets.quotKerEquivRange.symm.toLinearMap

theorem connecting_apply (x : T.LocalLifts) :
    T.connecting (T.localTargets.rangeRestrict x) = T.liftClass x := by
  unfold connecting
  have he : T.localTargets.rangeRestrict x = ⟨T.localTargets x, LinearMap.mem_range_self _ _⟩ := rfl
  rw [he]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem connecting_zero_iff (x : T.LocalLifts) :
    T.connecting (T.localTargets.rangeRestrict x) = 0 ↔
      ∃ y : T.LocalLifts, T.localTargets y = T.localTargets x ∧ T.mismatch y = 0 := by
  rw [connecting_apply]
  constructor
  · intro h
    have hr : T.mismatch x ∈ LinearMap.range T.boundary :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨d, hd⟩ := hr
    refine ⟨x - T.correctionLift d, ?_, ?_⟩
    · simp
    · rw [map_sub]
      exact sub_eq_zero.mpr hd.symm
  · rintro ⟨y, hy, hm⟩
    rw [← T.liftClass_independent hy]
    change (LinearMap.range T.boundary).mkQ (T.mismatch y) = 0
    rw [hm, map_zero]

end HigherDescent

end Incidence.Linearized
