module

public import CRT.Algebraic.Deformation.Lifting.MovingBoundary

/-! # A best approximate cochain retraction with an inverse-gap estimate -/

@[expose] public section
noncomputable section
namespace Incidence.Relative
open LinearMap Linearized Module
open scoped InnerProductSpace
variable {K X Y : Type} [RCLike K] [NormedAddCommGroup X] [InnerProductSpace K X]
  [FiniteDimensional K X] [NormedAddCommGroup Y] [InnerProductSpace K Y]
  [FiniteDimensional K Y] (d : X →ₗ[K] Y) (S : Submodule K X)

/-- Keep the component already in S. Reconstruct the remaining signal
by the least-norm correction inside S. -/
def repair : X →ₗ[K] S :=
  S.orthogonalProjectionOnto.toLinearMap +
    (ker (d.comp S.subtype))ᗮ.subtype.comp
      ((reconstructLinear (d.comp S.subtype)).comp (d.comp Sᗮ.starProjection.toLinearMap))

omit [FiniteDimensional K Y] in
theorem repair_apply (x : X) :
    (repair d S x).val = S.starProjection x +
      (reconstruct (d.comp S.subtype) (d (Sᗮ.starProjection x))).val.val := rfl

omit [FiniteDimensional K Y] in
theorem retracts (s : S) : repair d S s.val = s := by
  have e : Sᗮ.starProjection s.val = 0 := by
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr s.property,
      sub_self]
  change S.orthogonalProjectionOnto s.val + ((reconstructLinear (d.comp S.subtype))
    (d (Sᗮ.starProjection s.val))).val = s
  rw [e,map_zero,map_zero,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact add_zero _

theorem discrepancy (x : X) :
    d x - d (repair d S x).val = (signal d S x).val := by
  let A := d.comp S.subtype
  have a : d (reconstruct A (d (Sᗮ.starProjection x))).val.val =
      (S.map d).starProjection (d (Sᗮ.starProjection x)) := by
    have e : range A = S.map d := by rw [show A = _ from rfl,range_comp,Submodule.range_subtype]
    exact (reconstruct_image A _).trans
      (congrArg (fun U : Submodule K Y => U.starProjection (d (Sᗮ.starProjection x))) e)
  have b : d (S.starProjection x) ∈ S.map d := ⟨_,S.starProjection_apply_mem x,rfl⟩
  rw [repair_apply,map_add,a,signal_apply,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_orthogonal_val,map_sub,map_sub,
    Submodule.starProjection_eq_self_iff.mpr b]
  abel

theorem best (x : X) (s : S) :
    ‖d x - d s‖^2 = ‖(signal d S x).val‖^2 + ‖d (repair d S x).val - d s‖^2 := by
  let r := repair d S x
  have a := (Submodule.mem_orthogonal _ _).mp (signal d S x).property.2
    (d r.val - d s) ((S.map d).sub_mem ⟨_,r.property,rfl⟩ ⟨_,s.property,rfl⟩)
  have b := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a
  rw [← discrepancy] at b
  rw [← discrepancy]
  simpa only [r,sub_add_sub_cancel,pow_two,add_comm] using b

theorem commuting_iff :
    extra d S = ⊥ ↔ ∃ P : X →ₗ[K] S, (∀ s : S, P s.val = s) ∧ ∀ x, d (P x).val = d x := by
  constructor
  · intro e
    refine ⟨repair d S,retracts d S,fun x => (sub_eq_zero.mp ?_).symm⟩
    rw [discrepancy]
    exact (Submodule.eq_bot_iff _).mp e _ (signal d S x).property
  rintro ⟨P,_,e⟩
  rw [preserved,Submodule.eq_top_iff']
  exact fun x => (lost d S x).mp ⟨_,(P x).property,e x⟩

omit [FiniteDimensional K Y] in
theorem repair_bound {c : ℝ} (hc : 0 < c) (h : Active d S c) (x : X) :
    ‖(repair d S x).val‖ ≤ (1 + ‖d.toContinuousLinearMap‖ / c) * ‖x‖ := by
  let u := reconstruct (d.comp S.subtype) (d (Sᗮ.starProjection x))
  have a : c * ‖u.val.val‖ ≤ ‖d.toContinuousLinearMap‖ * ‖x‖ := by
    refine (h u).trans ?_
    change ‖(d.comp S.subtype) u.val‖ ≤ _
    rw [show u = _ from rfl,reconstruct_image]
    exact (Submodule.norm_starProjection_apply_le _ _).trans
      ((d.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (Sᗮ.norm_starProjection_apply_le x) (norm_nonneg _)))
  rw [repair_apply,add_mul,one_mul,div_mul_eq_mul_div]
  exact (norm_add_le _ _).trans (add_le_add (S.norm_starProjection_apply_le x)
    ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact a)))

end Incidence.Relative
