module

public import CRT.Algebraic.Deformation.Lifting.PlaneDistance

/-! # Conditioning on Grassmannian strata -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [FiniteDimensional K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

open Linearized Module

theorem dimension :
    finrank K (extra d S) + finrank K S + finrank K (ker d) =
      finrank K X + finrank K ↥(S ⊓ ker d) := by
  have a := (S ⊔ ker d).finrank_quotient_add_finrank
  rw [(realize d S).finrank_eq] at a
  have b := S.finrank_sup_add_finrank_inf_eq (ker d)
  omega

/-- A lower singular bound is needed only off the restricted kernel. -/
def Active (c : ℝ) := ∀ u : (ker (d.comp S.subtype))ᗮ, c * ‖u‖ ≤ ‖d u.val.val‖

omit [FiniteDimensional K Y] in
theorem available : ∃ c, 0 < c ∧ Active d S c := positive_gap (d.comp S.subtype)

theorem moving_one (T : Submodule K X) {c : ℝ} (hc : 0 < c) (h : Active d S c) :
    Directed (S.map d) (T.map d)
      (‖d.toContinuousLinearMap‖ * ‖S.starProjection - T.starProjection‖ / c) := by
  intro y hy
  let L := d.comp S.subtype
  have m : y ∈ range L := by
    obtain ⟨x,a,e⟩ := hy
    exact ⟨⟨x,a⟩,e⟩
  let u := reconstruct L y
  let x := u.val.val
  have e : d x = y := (reconstruct_image L y).trans (Submodule.starProjection_eq_self_iff.mpr m)
  have b : ‖x‖ ≤ ‖y‖ / c := by
    rw [le_div_iff₀ hc,mul_comm,← e]
    exact h u
  have f : S.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr u.val.property
  have r : (T.map d)ᗮ.starProjection (d (T.starProjection x)) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (show d (T.starProjection x) ∈ T.map d from
        ⟨_,T.starProjection_apply_mem x,rfl⟩),sub_self]
  have k := (S.starProjection - T.starProjection).le_opNorm x
  rw [_root_.sub_apply,f] at k
  calc
    _ = ‖(T.map d)ᗮ.starProjection (d (x-T.starProjection x))‖ := by
      rw [map_sub,map_sub,e,r,sub_zero]
    _ ≤ _ := (T.map d)ᗮ.norm_starProjection_apply_le _
    _ ≤ _ := d.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖d.toContinuousLinearMap‖ * (‖S.starProjection - T.starProjection‖ * (‖y‖/c)) :=
      mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem movement (T : Submodule K X) {c : ℝ} (hc : 0 < c)
    (hs : Active d S c) (ht : Active d T c) :
    ‖(S.map d)ᗮ.starProjection - (T.map d)ᗮ.starProjection‖ ≤
      ‖d.toContinuousLinearMap‖ * ‖S.starProjection - T.starProjection‖ / c := by
  have t := moving_one d T S hc ht
  rw [norm_sub_rev T.starProjection] at t
  rw [Submodule.starProjection_orthogonal',Submodule.starProjection_orthogonal',
    sub_sub_sub_cancel_left,norm_sub_rev]
  exact distance (by positivity) (moving_one d S T hc hs) t

theorem below_one {U V : Submodule K Y} (h : ‖U.starProjection - V.starProjection‖ < 1) :
    finrank K U ≤ finrank K V := by
  let f := V.orthogonalProjectionOnto.toLinearMap.comp U.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  rw [injective_iff_map_eq_zero]
  intro x e
  by_contra hx
  have eq : V.starProjection x.val = 0 := congrArg Subtype.val e
  have b := (U.starProjection - V.starProjection).le_opNorm x.val
  rw [_root_.sub_apply,eq,sub_zero,Submodule.starProjection_eq_self_iff.mpr x.property] at b
  exact (not_lt_of_ge b) (mul_lt_of_lt_one_left (show 0 < ‖x.val‖ from norm_pos_iff.mpr (fun e => hx (Subtype.ext e))) h)

theorem rank_loss {U V : Submodule K Y} (h : finrank K U ≠ finrank K V) :
    ‖U.starProjection - V.starProjection‖ = 1 := by
  have bound (A B : Submodule K Y) : Directed A B 1 := fun y _ => by
    rw [one_mul]
    exact Bᗮ.norm_starProjection_apply_le _
  refine le_antisymm (distance zero_le_one (bound U V) (bound V U)) (le_of_not_gt fun e => ?_)
  exact h (le_antisymm (below_one e) (below_one (by rwa [norm_sub_rev])))

end Incidence.Relative
