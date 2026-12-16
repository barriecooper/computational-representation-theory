module

public import CRT.Algebraic.Deformation.StagedObstruction

/-! # The defect as the realized part of existing descent obstructions -/

@[expose] public section
noncomputable section
namespace Incidence.Gluing
open LinearMap
variable {R X Y H Z : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
  [AddCommGroup Z] [Module R Z]
  (A : X →ₗ[R] Y) (D : X →ₗ[R] H)

/-- Identification by a complete zero test, retaining the map on representatives. -/
def identify (L : X →ₗ[R] Z) (ontoL : Function.Surjective L)
    (e : ∀ x, L x = 0 ↔ ∃ z, A z = A x ∧ D z = 0) :
    Defect A D ≃ₗ[R] Z :=
  ((obstruction A D).quotKerEquivOfSurjective (represented A D)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (show ker (obstruction A D) = ker L from by
      ext x
      rw [mem_ker,mem_ker,vanish,e])).trans (L.quotKerEquivOfSurjective ontoL))

theorem identify_apply (L : X →ₗ[R] Z) (s : Function.Surjective L)
    (e : ∀ x, L x = 0 ↔ ∃ z, A z = A x ∧ D z = 0) (x : X) :
    identify A D L s e (obstruction A D x) = L x := by
  let j := (obstruction A D).quotKerEquivOfSurjective (represented A D)
  have h : obstruction A D x = j ((ker (obstruction A D)).mkQ x) := rfl
  rw [h]
  unfold identify
  simp only [LinearEquiv.trans_apply]
  rw [show j = _ from rfl,LinearEquiv.symm_apply_apply]
  rfl

/-- Redundant, rebracketed or permuted tests have canonically equivalent
defects when they impose the same matching condition. -/
def reindex (E : X →ₗ[R] Z) (h : ∀ x, E x = 0 ↔ D x = 0) :
    Defect A D ≃ₗ[R] Defect A E :=
  identify A D _ (represented A E) fun x => by simp only [vanish,h]

/-- Corestrict to the image of the classical connecting map. -/
def image (L : range A →ₗ[R] Z)
    (h : ∀ x, L (A.rangeRestrict x) = 0 ↔ ∃ z, A z = A x ∧ D z = 0) :
    Defect A D ≃ₗ[R] range L :=
  identify A D (L.rangeRestrict.comp A.rangeRestrict) (by
    rintro ⟨_,u,rfl⟩
    obtain ⟨x,e⟩ := u.property
    exact ⟨x,Subtype.ext (congrArg L (show A.rangeRestrict x = u from Subtype.ext e))⟩)
      (fun x => (show L.rangeRestrict (A.rangeRestrict x) = 0 ↔ _ from
        ⟨fun e => (h x).mp (congrArg Subtype.val e),fun e => Subtype.ext ((h x).mpr e)⟩))

end Incidence.Gluing

namespace Incidence.Linearized
open LinearMap
variable {R X Y Z A B C : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

def HigherDescent.realized (T : HigherDescent R X Y Z A B) :
    Gluing.Defect T.localTargets T.mismatch ≃ₗ[R] range T.connecting :=
  Gluing.image _ _ _ T.connecting_zero_iff

def TwoChart.realized (T : TwoChart R X Y Z A B C) :
    Gluing.Defect T.localTargets T.localDifference ≃ₗ[R] range T.connecting :=
  Gluing.image _ _ _ fun x => by
    rw [← mem_ker,← T.range_matchingTargets]
    constructor
    · rintro ⟨z,e⟩
      exact ⟨z.val,congrArg Subtype.val e,z.property⟩
    · rintro ⟨z,e,h⟩
      exact ⟨⟨z,h⟩,Subtype.ext e⟩

end Incidence.Linearized
