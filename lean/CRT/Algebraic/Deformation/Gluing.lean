module

public import CRT.Algebraic.Deformation.Lifting.OverlapMaps
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # The interface exact sequence for a bank of local equations -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing

open LinearMap
variable {R X Y H : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  (A : X →ₗ[R] Y) (D : X →ₗ[R] H)

/-- The global operator retains only matched variables. -/
def joint := A.comp (ker D).subtype

/-- Homogeneous adjustments of local solutions are the overlap boundaries.
Only attainable differences enter the middle term. -/
def overlap : Linearized.OverlapComplex R (ker A) (range D) (range D) where
  d₀ := D.rangeRestrict.comp (ker A).subtype
  d₁ := 0
  square := by ext; simp

def adjust := (overlap A D).d₀

def obstruction := (range (adjust A D)).mkQ.comp D.rangeRestrict

theorem vanish (x : X) : obstruction A D x = 0 ↔ ∃ z, A z = A x ∧ D z = 0 := by
  change Submodule.Quotient.mk (p := range (adjust A D)) (D.rangeRestrict x) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨k,h⟩
    have e : D k.val = D x := congrArg Subtype.val h
    exact ⟨x-k.val, by rw [map_sub,mem_ker.mp k.property,sub_zero],
      by rw [map_sub,e,sub_self]⟩
  · rintro ⟨z,h,e⟩
    exact ⟨⟨x-z,mem_ker.mpr (by rw [map_sub,h,sub_self])⟩,
      Subtype.ext (show D (x-z) = D x by rw [map_sub,e,sub_zero])⟩

theorem independent {x z : X} (h : A x = A z) :
    obstruction A D x = obstruction A D z := by
  rw [← sub_eq_zero,← map_sub,vanish]
  exact ⟨0,by rw [map_zero,map_sub,h,sub_self],map_zero _⟩

def descend : range D →ₗ[R] Y ⧸ range (joint A D) :=
  ((ker D).liftQ ((range (joint A D)).mkQ.comp A) (by
    intro x hx
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨⟨x,hx⟩,rfl⟩)).comp
      D.quotKerEquivRange.symm.toLinearMap

theorem descend_apply (x : X) : descend A D (D.rangeRestrict x) =
    (range (joint A D)).mkQ (A x) := by
  have h : D.rangeRestrict x = D.quotKerEquivRange ((ker D).mkQ x) := rfl
  rw [h]
  simp [descend]

def forget : (Y ⧸ range (joint A D)) →ₗ[R] Y ⧸ range A :=
  (range (joint A D)).liftQ (range A).mkQ (by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val,rfl⟩)

theorem exact_middle (u : range D) : descend A D u = 0 ↔ u ∈ range (adjust A D) := by
  obtain ⟨x,rfl⟩ := (show ∃ x, D.rangeRestrict x = u from u.property.imp fun _ h => Subtype.ext h)
  rw [descend_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    ← Submodule.Quotient.mk_eq_zero (p := range (adjust A D))]
  change _ ↔ obstruction A D x = 0
  rw [vanish]
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,h,z.property⟩,fun ⟨z,h,e⟩ => ⟨⟨z,e⟩,h⟩⟩

theorem exact_right (q : Y ⧸ range (joint A D)) :
    forget A D q = 0 ↔ q ∈ range (descend A D) := by
  constructor
  · induction q using Submodule.Quotient.induction_on with
    | _ y =>
      intro h
      obtain ⟨x,rfl⟩ := (Submodule.Quotient.mk_eq_zero (range A) (x := y)).mp h
      exact ⟨_,descend_apply A D x⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := (show ∃ x, D.rangeRestrict x = u from u.property.imp fun _ h => Subtype.ext h)
    rw [descend_apply]
    exact (Submodule.Quotient.mk_eq_zero (range A)).mpr ⟨x,rfl⟩

theorem onto : Function.Surjective (forget A D) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ y => exact ⟨(range (joint A D)).mkQ y,rfl⟩

def includeKer : ker (joint A D) →ₗ[R] ker A :=
  ((ker D).subtype.comp (ker (joint A D)).subtype).codRestrict _ fun z => z.property

theorem mono : Function.Injective (includeKer A D) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : ker A => t.val) h))

theorem exact_left (z : ker A) : adjust A D z = 0 ↔ z ∈ range (includeKer A D) := by
  constructor
  · intro h
    exact ⟨⟨⟨z.val,congrArg Subtype.val h⟩,z.property⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext x.val.property

end Incidence.Gluing
