module

public import CRT.Algebraic.Deformation.Lifting.RelativeSequence
public import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction

/-! # Orthogonal realization and the exact price of losing boundaries -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [AddCommGroup X] [Module K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

theorem nested {U V : Submodule K Y} (h : U ≤ V) (y : Y) :
    Uᗮ.starProjection y = Vᗮ.starProjection y + (V ⊓ Uᗮ).starProjection y := by
  have a : V.starProjection y - U.starProjection y ∈ Uᗮ := by
    have t : y - V.starProjection y ∈ Uᗮ :=
      (U.mem_orthogonal _).mpr fun z hz =>
        (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal y) z (h hz)
    simpa using Uᗮ.sub_mem (U.sub_starProjection_mem_orthogonal y) t
  have b : (V ⊓ Uᗮ).starProjection y = V.starProjection y - U.starProjection y := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact ⟨V.sub_mem (V.starProjection_apply_mem y) (h (U.starProjection_apply_mem y)),a⟩
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    rw [inner_add_right,(V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal y) z hz.1,
      inner_eq_zero_symm.mp ((U.mem_orthogonal _).mp hz.2 _ (U.starProjection_apply_mem y)),add_zero]
  rw [b,Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val]
  abel

theorem nested_cost {U V : Submodule K Y} (h : U ≤ V) (y : Y) :
    ‖Uᗮ.starProjection y‖^2 = ‖Vᗮ.starProjection y‖^2 + ‖(V ⊓ Uᗮ).starProjection y‖^2 := by
  rw [nested h]
  have e := (V.mem_orthogonal _).mp (Vᗮ.starProjection_apply_mem y) _
    ((V ⊓ Uᗮ).starProjection_apply_mem y).1
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_eq_zero_symm.mp e)

abbrev extra := range d ⊓ (S.map d)ᗮ

def signal : X →ₗ[K] extra d S := (extra d S).orthogonalProjectionOnto.toLinearMap.comp d

theorem signal_apply (x : X) : (signal d S x).val = (S.map d)ᗮ.starProjection (d x) := by
  rw [nested (image_le d S),Submodule.starProjection_orthogonal_val,
    (range d).starProjection_eq_self_iff.mpr (mem_range_self d x),sub_self,zero_add]
  rfl

theorem signal_ker : ker (signal d S) = S ⊔ ker d := by
  ext x
  rw [mem_ker,← lost,← Subtype.val_inj,signal_apply,Submodule.starProjection_orthogonal_val]
  change _ - _ = (0 : Y) ↔ _
  rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]

theorem signal_onto : Function.Surjective (signal d S) := by
  intro y
  obtain ⟨x,e⟩ := y.property.1
  exact ⟨x,Subtype.ext (by rw [signal_apply,e]
                           exact Submodule.starProjection_eq_self_iff.mpr y.property.2)⟩

def realize : (X ⧸ (S ⊔ ker d)) ≃ₗ[K] extra d S :=
  (Submodule.quotEquivOfEq _ _ (signal_ker d S).symm).trans
    ((signal d S).quotKerEquivOfSurjective (signal_onto d S))

theorem realize_apply (x : X) : realize d S ((S ⊔ ker d).mkQ x) = signal d S x := rfl

theorem price (y : Y) :
    ‖(S.map d)ᗮ.starProjection y‖^2 =
      ‖(range d)ᗮ.starProjection y‖^2 + ‖(extra d S).starProjection y‖^2 :=
  nested_cost (image_le d S) y

theorem preserved : extra d S = ⊥ ↔ S ⊔ ker d = ⊤ := by
  rw [← signal_ker,ker_eq_top]
  constructor
  · intro h
    ext x
    exact (Submodule.eq_bot_iff _).mp h _ (signal d S x).property
  intro e
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨z,hz⟩ := signal_onto d S ⟨x,hx⟩
  rw [e] at hz
  exact congrArg Subtype.val hz.symm

end Incidence.Relative
