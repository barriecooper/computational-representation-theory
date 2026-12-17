module

public import CRT.Representations.Summands.Cells
public import CRT.Algebraic.Deformation.Lifting.RelativeSequence

/-! # Linear policies on ordered correction blocks -/

@[expose] public section
noncomputable section
namespace Incidence.Summands
open LinearMap

theorem coverage {k H E : Type} [CommRing k] [AddCommGroup H] [Module k H]
    [AddCommGroup E] [Module k E] (d : H →ₗ[k] E) (S : Submodule k H) :
    S.map d = range d ↔ S ⊔ ker d = ⊤ := by
  constructor
  · intro e
    apply top_unique
    intro x _
    exact (Relative.lost d S x).mp (by rw [e]; exact ⟨x,rfl⟩)
  · intro e
    apply le_antisymm (Relative.image_le d S)
    rintro _ ⟨x,rfl⟩
    exact (Relative.lost d S x).mpr (by rw [e]; trivial)

variable {I J K : Type} {X Y : Rep I} [Fintype J] [Fintype K]
  (A : Blocks X J) (B : Blocks Y K) (S : Submodule ℂ (Y.V →ₗ[ℂ] X.V))

theorem permitted (d : I → Y.V →ₗ[ℂ] X.V) :
    d ∈ S.map (differential X Y) ↔
      ∃ u ∈ S.map (coordinates A B).toLinearMap, ∀ p,
        differential (A.obj p.1) (B.obj p.2) (u p) = rows A B p d := by
  constructor
  · rintro ⟨h,m,rfl⟩
    exact ⟨_,⟨h,m,rfl⟩,fun p => (separate A B p h).symm⟩
  · rintro ⟨_,⟨h,m,rfl⟩,e⟩
    exact ⟨h,m,row_ext A B (fun p => (separate A B p h).trans (e p))⟩

theorem all_permitted :
    (∀ d, (∀ p, rows A B p d ∈ range (differential (A.obj p.1) (B.obj p.2))) →
      d ∈ S.map (differential X Y)) ↔ S ⊔ ker (differential X Y) = ⊤ := by
  rw [← coverage]
  simp_rw [← range_iff A B]
  exact ⟨fun h => le_antisymm (Relative.image_le _ _) (fun {d} => h d),
    fun e d h => e.symm ▸ h⟩

end Incidence.Summands
