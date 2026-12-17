module

public import CRT.Algebraic.Deformation.DescentDefect
public import CRT.Algebraic.Deformation.Lifting.OverlapMaps

/-! # Restriction of boundaries in fixed cocycle coordinates -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
variable {K X Y : Type} [CommRing K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

theorem image_le : S.map d ≤ range d := fun _ ⟨x,_,h⟩ => ⟨x,h⟩

theorem lost (x : X) : d x ∈ S.map d ↔ x ∈ S ⊔ ker d := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨s,m,e⟩
    exact ⟨s,m,x-s,mem_ker.mpr (by rw [map_sub,e,sub_self]),add_sub_cancel _ _⟩
  · rintro ⟨s,m,k,h,rfl⟩
    exact ⟨s,m,by rw [map_add,mem_ker.mp h,add_zero]⟩

def send : (X ⧸ (S ⊔ ker d)) →ₗ[K] Y ⧸ S.map d :=
  (S ⊔ ker d).liftQ ((S.map d).mkQ.comp d) fun x h =>
    (Submodule.Quotient.mk_eq_zero _).mpr ((lost d S x).mpr h)

def forget : (Y ⧸ S.map d) →ₗ[K] Y ⧸ range d :=
  (S.map d).liftQ (range d).mkQ fun _ h =>
    (Submodule.Quotient.mk_eq_zero _).mpr (image_le d S h)

theorem mono : Function.Injective (send d S) := by
  rw [injective_iff_map_eq_zero]
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    exact fun e => (Submodule.Quotient.mk_eq_zero _).mpr
      ((lost d S x).mp ((Submodule.Quotient.mk_eq_zero _).mp e))

theorem middle : ker (forget d S) = range (send d S) := by
  ext q
  constructor
  · induction q using Submodule.Quotient.induction_on with
    | _ y =>
      intro e
      obtain ⟨x,rfl⟩ := (Submodule.Quotient.mk_eq_zero (range d) (x := y)).mp e
      exact ⟨(S ⊔ ker d).mkQ x,rfl⟩
  · rintro ⟨u,rfl⟩
    induction u using Submodule.Quotient.induction_on with
    | _ x => exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

theorem onto : Function.Surjective (forget d S) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ y => exact ⟨(S.map d).mkQ y,rfl⟩

def policy {H : Type} [AddCommGroup H] [Module K H] (D : X →ₗ[K] H) (e : ker D = S) :
    Gluing.Defect d D ≃ₗ[K] X ⧸ (S ⊔ ker d) :=
  Gluing.identify d D _ (Submodule.mkQ_surjective _) fun x => by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← lost,← e]
    exact ⟨fun ⟨z,h,a⟩ => ⟨z,a,h⟩,fun ⟨z,a,h⟩ => ⟨z,h,a⟩⟩

end Incidence.Relative
